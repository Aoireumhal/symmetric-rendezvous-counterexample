module

public import PhysicalTree

/-! A uniform single-player lower bound for arbitrary physical response
trees against the actual fixed-home Anderson–Weber searcher. First fix
the number of disclosed rounds, then send the number of locations to
infinity. The responding tree may be chosen anew at every size. -/
public section
namespace RendezvousReply
open Finset Filter
noncomputable section

@[expose] def nodeBudget : ℕ→ℕ
  | 0 => 0
  | k+1 => 1+2*nodeBudget k

private theorem rare {n k L} (T : GameTree n k) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    T.unsafe.card*L^2≤nodeBudget k*(n+2) := by
  induction T with
  | leaf => simp [GameTree.unsafe,nodeBudget]
  | @node k x w t iw it =>
    have hx := (RendezvousPaths.degree_shell x hlo hhi).2
    have hh :(RendezvousPaths.heavy x∪(w.unsafe∪t.unsafe)).card≤
        (RendezvousPaths.heavy x).card+(w.unsafe.card+t.unsafe.card) :=
      (card_union_le _ _).trans (Nat.add_le_add_left (card_union_le _ _) _)
    have scale:=Nat.mul_le_mul_right (L^2) hh
    dsimp [GameTree.unsafe,nodeBudget]; nlinarith only [hx,iw,it,scale]

@[expose] def costBudget : ℕ→ℝ
  | 0 => 0
  | k+1 => costBudget k+5001*((k:ℝ)+1)+1

private theorem cb_nonneg (k : ℕ) : 0≤costBudget k := by
  induction k with
  | zero => rfl
  | succ k ih => dsimp [costBudget]; positivity

private theorem loss_bound (s : Parameters) {n L} (hL : 16≤L) (hlo : L^3≤n+2) (k : ℕ) :
    horizonLoss s n L k≤s.c*(attenuation s)^k+costBudget k/L := by
  have hLr : (1:ℝ)≤L := by exact_mod_cast (show 1≤L by omega)
  have hLpos : (0:ℝ)<L := by linarith
  have hNr : (L:ℝ)≤(n+2:ℕ) := by
    exact_mod_cast (show L≤n+2 by nlinarith only [hlo,Nat.le_self_pow (by decide : 3≠0) L])
  have hδ : 1/(n+2:ℕ)≤1/(L:ℝ) := one_div_le_one_div_of_le hLpos hNr
  have hε : pathError n L≤5001/(L:ℝ) := by
    dsimp [pathError]; simp only [div_eq_mul_inv] at hδ ⊢; linarith only [hδ]
  have ηlo : 0≤attenuation s := by dsimp [attenuation]; linarith only [s.pos,s.qpos]
  have ηhi : attenuation s≤1 := by dsimp [attenuation]; linarith only [s.pq,s.qpos]
  induction k with
  | zero => simp [horizonLoss,costBudget]
  | succ k ih =>
    have step := mul_le_mul_of_nonneg_left ih ηlo
    have err := mul_le_mul_of_nonneg_right ηhi (div_nonneg (cb_nonneg k) hLpos.le)
    have each := mul_le_mul_of_nonneg_left hε (show (0:ℝ)≤(k:ℝ)+1 by positivity)
    rw [horizonLoss,costBudget,pow_succ]; simp only [div_eq_mul_inv] at step err each hδ ⊢; nlinarith only [step,err,each,hδ]

/-- Explicit preasymptotic bound uniform in the tree. -/
theorem uniform_finite {n L k} (s : Parameters) (T : GameTree n k) (hL : 16≤L)
    (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    s.c-s.c*(attenuation s)^k-(costBudget k+2*s.c*(nodeBudget k:ℝ))/L ≤
      homeMean univ (fun b ↦ T.value s b) := by
  let V:= T.unsafeᶜ
  let N:=n+2
  let z : ℝ := (T.unsafe.card:ℝ)/N
  let a : ℝ := (V.card:ℝ)/N
  have Npos : (0:ℝ)<N := by dsimp [N]; positivity
  have Lpos : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have Lbig : (1:ℝ)≤L := by exact_mod_cast (show 1≤L by omega)
  have hc : 0≤s.c := by linarith only [s.low]
  have hz : 0≤z := div_nonneg (Nat.cast_nonneg _) Npos.le
  have ha : 0≤a := div_nonneg (Nat.cast_nonneg _) Npos.le
  have split : z+a=1 := by
    have hh : (T.unsafe.card:ℝ)+V.card=(N:ℝ) := by exact_mod_cast (show T.unsafe.card+V.card=N by simpa [V,N] using T.unsafe.card_add_card_compl)
    dsimp [z,a]; rw [←add_div,hh,div_self Npos.ne']
  have hrare := rare T hlo hhi
  have r' : (T.unsafe.card:ℝ)*L^2≤(nodeBudget k:ℝ)*N := by exact_mod_cast hrare
  have scarce : z≤(nodeBudget k:ℝ)/L := by
    apply (div_le_div_iff₀ Npos Lpos).2
    exact (mul_le_mul_of_nonneg_left (by nlinarith only [Lbig,sq_nonneg ((L:ℝ)-1)] : (L:ℝ)≤L^2) (Nat.cast_nonneg _)).trans r'
  have localBound := finite_response_lower s T hL hlo hhi V (disjoint_left.2 (fun _ hv hi ↦ (mem_compl.1 hv) hi))
  have hW := loss_bound s hL hlo k
  have lo := mul_le_mul_of_nonneg_left localBound ha
  have η : 0≤attenuation s := by dsimp [attenuation]; linarith only [s.pos,s.qpos]
  have hLoss := loss_nonneg s n L k
  have ls := mul_le_mul_of_nonneg_right (show a≤1 by linarith only [split,hz]) hLoss
  have zz := mul_le_mul_of_nonneg_left scarce (mul_nonneg (by norm_num : (0:ℝ)≤2) hc)
  have sq := mul_nonneg hc (sq_nonneg (1-a))
  have vPos (b : Fin N) : 0≤T.value s b := (game_value_range s b T).1
  have tot : a*homeMean V (fun b ↦ T.value s b)≤homeMean univ (fun b ↦ T.value s b) := by
    have hsum:=sum_le_sum_of_subset_of_nonneg (s:=V) (t:=univ) (subset_univ _) (fun b _ _ ↦ vPos b)
    have h := div_le_div_of_nonneg_right hsum Npos.le
    unfold homeMean; simp only [card_univ,Fintype.card_fin]
    by_cases hv : V.card=0
    · have he := card_eq_zero.mp hv
      simpa [a,he,N] using h
    · have hv' : (V.card:ℝ)≠0 := by exact_mod_cast hv
      dsimp [a]; convert h using 1; field_simp
  change s.c*a-horizonLoss s n L k≤_ at localBound
  change a*(s.c*a-horizonLoss s n L k)≤_ at lo
  have weak : s.c*(1-2*z)-horizonLoss s n L k≤homeMean univ (fun b ↦ T.value s b) := by
    rw [show z=1-a by linarith only [split]]
    nlinarith only [sq,lo,ls,tot]
  simp only [div_eq_mul_inv] at zz hW ⊢
  nlinarith only [weak,hW,zz]

/-- Even an entirely new arbitrary physical role-feedback tree at each
size cannot improve the Anderson–Weber first-order cost. By allowing a
different tree per private seed the same bound holds after randomization. -/
theorem classical_physical_response :
    ∀ ε : ℝ,0<ε → ∃ k : ℕ,∀ᶠ n : ℕ in atTop,∀ T : GameTree n k,
      Rendezvous.awConstant-ε≤homeMean univ (fun b ↦ T.value classicalParameters b) := by
  let s:=classicalParameters
  have hη : attenuation s∈Set.Ico (0:ℝ) 1 := by
    dsimp [attenuation]; constructor <;> linarith only [s.pq,s.pos,s.qpos,s.small]
  intro ε hε
  have hε' : 0<ε/2 := by linarith
  have decay := (tendsto_pow_atTop_nhds_zero_of_lt_one hη.1 hη.2).const_mul s.c
  simp only [mul_zero] at decay
  obtain ⟨k,hk⟩ := (decay.eventually_lt_const hε').exists
  let M:=costBudget k+2*s.c*(nodeBudget k:ℝ)
  obtain ⟨u,hu⟩ := exists_nat_ge (2*M/ε)
  let j:=max 16 u
  refine ⟨k,?_⟩
  filter_upwards [eventually_ge_atTop (j^3)] with n hn
  obtain ⟨L,hlo,hhi⟩:=RendezvousPaths.cube_shell (n+2)
  have hj : j≤L := by
    by_contra! hh
    have hh' := Nat.pow_le_pow_left (show L+1≤j by omega) 3
    omega
  have h16 : 16≤L := (le_max_left ..).trans hj
  have uL : u≤L := (le_max_right ..).trans hj
  have Lpos : (0:ℝ)<L := by exact_mod_cast (show 0<L by omega)
  have Mbound : M/(L:ℝ)≤ε/2 := by
    apply (div_le_iff₀ Lpos).2
    have hh := (div_le_iff₀ hε).1 (hu.trans (by exact_mod_cast uL : (u:ℝ)≤L))
    linarith only [hh]
  intro T
  have b:=uniform_finite s T h16 hlo hhi
  change s.c-s.c*attenuation s^k-M/L≤_ at b
  rw [parameters_optimal s]; linarith only [hk,Mbound,b]

end
end RendezvousReply
