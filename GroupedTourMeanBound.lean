module

public import GroupedTourCollision
import all PureBoardScale

/-! Averaging the sparse light board with the deterministic two-star gate. -/
@[expose] public section
namespace RendezvousGrouped
open Finset Rendezvous RendezvousSparse RendezvousExposure
noncomputable section

private theorem average_plus {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f : Ω → ℝ)
    (a b N : ℝ) (hN : 0<N) :
    (∑ x : Ω, (a+(f x+b)/N))/(Fintype.card Ω:ℝ) =
      a+((∑ x : Ω,f x)/(Fintype.card Ω:ℝ)+b)/N := by
  have hp : (0:ℝ)<Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  simp only [div_eq_mul_inv,add_mul,sum_add_distrib,← Finset.sum_mul,sum_const,
    card_univ,nsmul_eq_mul]
  field_simp

/-- A uniform finite upper bound for a pair of grouped mask prefixes. The
two star-gate sizes may be known exactly, but the number of different
light edges is allowed to depend on the independent private orderings. -/
theorem mean_two_home_upper {n L : ℕ} (hn : 6≤n+2) (hL : 2≤L)
    (size : 9*L≤3*(n+2)) (A B : CellMap L (n+2)) (I : Finset (Moment L))
    (r c : Location n) (board : Orders L × Orders L → Finset (Edge (n+2)))
    (light : ∀ X, lightPairs (board X) r c=I.image (doubleEdge A B X))
    (G : ℝ) (g0 : 0≤G) (g1 : G≤1)
    (gate_mass : ∀ X, prob (fun π : Renaming n =>
      RendezvousHeavy.gate (board X) {r} {c} (readout {r} {c} π))=G) :
    ((∑ X, prob (fun π : Renaming n => ∀ z∈board X,z.1≠π z.2)) /
      (Fintype.card (Orders L × Orders L):ℝ)) ≤
      G*Real.exp (-(I.card:ℝ)/(n+2:ℕ))+170/(n+2:ℕ) := by
  classical
  let N : ℝ := ((n+2:ℕ):ℝ)
  let x : ℝ := I.card
  let A0 := G*Real.exp (-x/N)
  have hN : 0<N := by dsimp [N]; positivity
  have hn0 : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have hn1 : (0:ℝ)<(n-1:ℕ) := by exact_mod_cast (by omega : 0<n-1)
  have nd1 : N≤2*(n:ℝ) := by dsimp [N]; exact_mod_cast (by omega : n+2≤2*n)
  have nd2 : N≤2*((n-1:ℕ):ℝ) := by dsimp [N]; exact_mod_cast (by omega : n+2≤2*(n-1))
  have nN : (n:ℝ)≤N := by dsimp [N]; exact_mod_cast (by omega : n≤n+2)
  have ix : x≤3*N := by
    have hi : I.card≤9*L := by simpa [Fintype.card_prod] using card_le_univ I
    dsimp [x,N]
    exact_mod_cast hi.trans size
  have point (X : Orders L × Orders L) :
      prob (fun π : Renaming n => ∀z∈board X,z.1≠π z.2) ≤
        A0+((collisionCount A B I X:ℝ)+87)/N := by
    let V := lightPairs (board X) r c
    let e : ℝ := collisionCount A B I X
    let q : ℝ := V.card
    let s : ℝ := (V.card-36:ℕ)
    have d : bounded V 9 := by simpa only [V,light] using doubleEdges_bounded A B X I
    have h := two_home_board_upper (board X) r c (D:=9) (by omega) d
    rw [gate_mass X] at h
    have cut : x≤s+(e+36) := by
      have parts : I.card ≤ V.card+collisionCount A B I X := by
        simpa only [V,light] using image_shortfall_le_collisions A B I X
      dsimp [x,s,e]
      exact_mod_cast (show I.card≤(V.card-36:ℕ)+(collisionCount A B I X+36) by omega)
    have qe : q≤x := by
      dsimp only [q,x,V]
      rw [light]
      exact_mod_cast card_image_le
    have hscale : s/N≤s/n := div_le_div_of_nonneg_left (by dsimp [s]; positivity) hn0 nN
    have lab := RendezvousStability.exp_lip (x:=x/N) (y:=s/N)
      (by dsimp [x]; positivity) (by dsimp [s]; positivity)
      (show 0≤(e+36)/N by dsimp [e]; positivity)
      (by rw [← add_div]; exact div_le_div_of_nonneg_right cut hN.le)
    have exp : Real.exp (-s/n)≤Real.exp (-x/N)+(e+36)/N := by
      have hmono := Real.exp_le_exp.mpr (neg_le_neg hscale)
      simp only [neg_div]
      linarith only [lab,hmono]
    have first : (19:ℝ)/n≤38/N := by
      rw [div_le_div_iff₀ hn0 hN]
      linarith only [nd1]
    have second : q/((n:ℝ)*(n-1:ℕ))≤12/N := by
      rw [div_le_div_iff₀ (mul_pos hn0 hn1) hN]
      have size₁ := mul_le_mul_of_nonneg_right (qe.trans ix) hN.le
      have size₂ := mul_le_mul nd1 nd2 hN.le (by positivity)
      nlinarith only [size₁,size₂]
    have plan : Real.exp (-s/n)+(19/n+q/((n:ℝ)*(n-1:ℕ)))≤
      Real.exp (-x/N)+(e+86)/N := by
      rw [show (e+86)/N=(e+36)/N+38/N+12/N by ring]
      linarith only [exp,first,second]
    have support := mul_le_mul_of_nonneg_right plan g0
    have e0 : 0≤(e+86)/N := by dsimp [e]; positivity
    have alloc := mul_le_mul_of_nonneg_left g1 e0
    have raw : prob (fun π : Renaming n => ∀z∈board X,z.1≠π z.2) ≤
        1/N+(Real.exp (-s/n)+(19/n+q/((n:ℝ)*(n-1:ℕ))))*G := by
      dsimp only [V,s,q,N]
      norm_num at h ⊢
      exact h
    change _≤A0+(e+87)/N
    unfold A0
    rw [show (e+87)/N=(e+86)/N+1/N by ring]
    nlinarith only [raw,support,alloc]
  have ag := sum_le_sum (s:=univ) (fun X _ => point X)
  have div := div_le_div_of_nonneg_right ag
    (Nat.cast_nonneg (Fintype.card (Orders L × Orders L)))
  have coll := mean_collisions_le hL A B I
  apply div.trans
  rw [average_plus _ _ _ N hN]
  change A0+(_+87)/N≤A0+170/N
  exact add_le_add_right (div_le_div_of_nonneg_right (by linarith only [coll]) hN.le) _

theorem mean_two_home_upper_of_size {N L : ℕ} (hn : 6≤N) (hL : 2≤L)
    (size : 9*L≤3*N) (A B : CellMap L N) (I : Finset (Moment L))
    (r c : Fin N) (board : Orders L × Orders L → Finset (Edge N))
    (light : ∀ X, lightPairs (board X) r c=I.image (doubleEdge A B X))
    (G : ℝ) (g0 : 0≤G) (g1 : G≤1)
    (gate_mass : ∀ X, prob (fun π : Equiv.Perm (Fin N) =>
      RendezvousHeavy.gate (board X) {r} {c} (readout {r} {c} π))=G) :
    ((∑ X, prob (fun π : Equiv.Perm (Fin N) => ∀ z∈board X,z.1≠π z.2)) /
      (Fintype.card (Orders L × Orders L):ℝ)) ≤
      G*Real.exp (-(I.card:ℝ)/N)+170/N := by
  obtain ⟨n,rfl⟩ : ∃ n,N=n+2 := ⟨N-2,by omega⟩
  exact mean_two_home_upper hn hL size A B I r c board light G g0 g1 gate_mass

end
end RendezvousGrouped
