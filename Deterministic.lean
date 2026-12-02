module

public import Paths
public import Scale

/-! The quantitative and asymptotic deterministic path estimate is proved
directly for the permutation model, independently of published inputs. -/
public section
namespace RendezvousPaths
open Finset Rendezvous RendezvousHeavy RendezvousScale Filter

private theorem heavy_card {N T L} (x : Fin T → Fin N) (hT : T≤4*N)
    (hL : 16≤L) (hlo : L^3≤N) (hhi : N<(L+1)^3) :
    (heavy x).card≤32*L := by
  have hLpos : 0<L := by omega
  have hp := Nat.pow_le_pow_left (show L+1≤2*L by omega) 3
  have h := (degree_shell x hlo hhi).2
  by_contra! hbig
  have hh := Nat.mul_lt_mul_of_pos_right hbig (pow_pos hLpos 2)
  nlinarith only [hh,h,hT,hhi,hp]

theorem board_avoids {N T} (x y : Fin T → Fin N) (π : Equiv.Perm (Fin N)) :
    (∀ z∈board x y,z.1≠π z.2) ↔ ∀ i,x i≠π (y i) := by
  constructor
  · intro h i; exact h _ (mem_image.2 ⟨i,mem_univ _,rfl⟩)
  · intro h z hz; obtain ⟨i,_,rfl⟩ := mem_image.1 hz; exact h i

/-- Uniform over all pairs of schedules and all horizons T≤4N. -/
theorem path_lower_light {n T J L : ℕ} (x y : Prefix n T) (hT : T≤4*(n+2))
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3)
    (hJ : J≤T) (hlight : ((board x y).filter (fun z ↦ z.1∉heavy x ∧ z.2∉heavy y)).card≤J) :
    Real.exp (-((J:ℝ)/(n+2:ℕ)))*kernel x y-5000/(L:ℝ) ≤
      prob (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) := by
  let N := n+2
  let R := heavy x
  let C := heavy y
  let s := R.card+C.card
  let K := N-s
  let D := (L+1)^2
  let B := board x y
  have hsize : s≤64*L := Nat.add_le_add (heavy_card x hT hL hlo hhi) (heavy_card y hT hL hlo hhi) |>.trans (by omega)
  have h128 : 128≤L^2 := by nlinarith only [Nat.pow_le_pow_left hL 2]
  have hk2 : 2*s≤N := by
    have ht := Nat.mul_le_mul_left L h128
    dsimp only [N]; nlinarith only [hsize,ht,hlo]
  have hNbig : 4≤N := by dsimp [N]; nlinarith only [Nat.pow_le_pow_left hL 3,hlo]
  have hK : 2≤K := by dsimp [K]; omega
  have hhalf : N≤2*K := by dsimp [K]; omega
  have htotal : K+s=N := by dsimp [K]; omega
  have hD : D≤4*L^2 := by
    have hh := Nat.pow_le_pow_left (show L+1≤2*L by omega) 2
    dsimp [D]; nlinarith only [hh]
  have hr := (degree_shell x hlo hhi).1
  have hc := (degree_shell y hlo hhi).1
  have hb := board_lower_light B R C (D:=D)
    (fun r h ↦ (row_card x y r).trans (hr r h)) (fun c h ↦ (column_card x y c).trans (hc c h)) hK hlight
  have hscale := loss (N:=(N:ℝ)) (K:=(K:ℝ)) (T:=(J:ℝ)) (s:=(s:ℝ)) (D:=(D:ℝ))
    (m:=(J:ℝ)) (L:=(L:ℝ)) (p:=kernel x y)
    (by exact_mod_cast (show 1≤L by omega)) (by exact_mod_cast hlo) (by exact_mod_cast hK)
    (Nat.cast_nonneg _) (by exact_mod_cast hsize) (by exact_mod_cast htotal) (by exact_mod_cast hhalf)
    (Nat.cast_nonneg _) (by exact_mod_cast hD) (Nat.cast_nonneg _) (le_refl _)
    (by exact_mod_cast hJ.trans hT) (kernel_unit x y).1 (kernel_unit x y).2
  have hround : ((K-1:ℕ):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤K)]; norm_num
  have hstar := sub_le_sub_right (actual_star x y) ((s:ℝ)^2/N)
  have he := mul_le_mul_of_nonneg_left hstar (le_max_left 0 (Real.exp (-(J:ℝ)/K)-((1+2*(D:ℝ))/K+J/((K:ℝ)*(K-1:ℕ)))))
  rw [← hround] at hscale
  have hfinal := (hscale.trans he).trans hb
  rw [show (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) = (fun π ↦ ∀ z∈B,z.1≠π z.2) by
    funext π; exact propext (board_avoids x y π).symm]
  simpa only [neg_div] using hfinal

/-- Uniform over all pairs of schedules and all horizons T≤4N. -/
theorem path_lower {n T L : ℕ} (x y : Prefix n T) (hT : T≤4*(n+2))
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    Real.exp (-((T:ℝ)/(n+2:ℕ)))*kernel x y-5000/(L:ℝ) ≤
      prob (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) :=
  path_lower_light x y hT hL hlo hhi (le_refl _) ((card_filter_le ..).trans (board_card x y))

/-- No external deterministic probability input is needed. -/
theorem dani_deterministic : DaniDeterministic := by
  intro ε hε
  obtain ⟨J,hJ⟩ := exists_nat_ge (5000/ε)
  let A := max 16 J
  filter_upwards [eventually_ge_atTop (A^3)] with n hn
  intro T hT x y
  obtain ⟨L,hlo,hhi⟩ := cube_shell (n+2)
  have hA : A≤L := by
    by_contra! hh
    have hp := Nat.pow_le_pow_left (show L+1≤A by omega) 3
    omega
  have hL : 16≤L := (le_max_left 16 J).trans hA
  have hjL : J≤L := (le_max_right 16 J).trans hA
  have he : 5000/(L:ℝ)≤ε := by
    apply (div_le_iff₀ (show (0:ℝ)<L by exact_mod_cast (show 0<L by omega))).2
    have hh : 5000 ≤ (J:ℝ)*ε := (div_le_iff₀ hε).1 hJ
    have hle := mul_le_mul_of_nonneg_right (show (J:ℝ)≤L by exact_mod_cast hjL) hε.le
    linarith
  exact (sub_le_sub_left he _).trans (path_lower x y hT hL hlo hhi)

theorem liminf_from_short_only (hs : DaniShort) :
    ENNReal.ofReal (69327992/102400000) ≤
      Filter.liminf (fun n : ℕ ↦ value n / ↑(n+2:ℕ)) atTop :=
  liminf_unrestricted_677 hs dani_deterministic

end RendezvousPaths
