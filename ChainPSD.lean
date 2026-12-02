module
public import Chain
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
@[expose] public section
namespace RendezvousChain
open Set
open scoped BigOperators
noncomputable section

/-- Finite positive semidefiniteness tested on arbitrary real signed coefficients. -/
def KernelPSD {ι : Type*} (K : ι → ι → ℝ) : Prop :=
  ∀ (S : Finset ι) (w : ι → ℝ),0≤∑ i∈S,∑ j∈S,w i*w j*K i j

theorem constant_psd {ι : Type*} : KernelPSD (fun _ _ : ι => (1:ℝ)) := by
  intro S w
  simp only [mul_one,←Finset.mul_sum,←Finset.sum_mul]
  exact mul_self_nonneg _

/-- The minimum kernel is a nonnegative sum of nested threshold Gram kernels.
Peeling its least level also proves the Schur product with any PSD kernel. -/
theorem min_schur {ι : Type*} (K : ι → ι → ℝ) (hk : KernelPSD K) {u : ι → ℝ}
    (hu : ∀ i,0≤u i) : KernelPSD (fun i j => K i j * min (u i) (u j)) := by
  classical
  intro S w
  suffices step : ∀ (T : Finset ι) (x : ι → ℝ), (∀ i∈T,0≤x i) →
      0≤∑ i∈T,∑ j∈T,w i*w j*(K i j*min (x i) (x j)) by exact step S u (fun i _=>hu i)
  intro T
  induction T using Finset.strongInduction with
  | H T ih =>
    intro x good
    rcases T.eq_empty_or_nonempty with rfl|ne
    · simp
    obtain ⟨m,hm,least⟩ := T.exists_min_image x ne
    let R := T.erase m
    let y (i : ι) := x i-x m
    have ypos (i) (hi : i∈T) : 0≤y i := sub_nonneg.mpr (least i hi)
    have reduced := ih R (Finset.erase_ssubset hm) y (fun i hi=>ypos i (Finset.mem_of_mem_erase hi))
    let H (i j : ι) := w i*w j*(K i j*min (y i) (y j))
    have zm : y m=0 := sub_self _
    have row (i) (hi : i∈T) : H i m=0 := by simp [H,zm,min_eq_right (ypos i hi)]
    have col (j) (hj : j∈T) : H m j=0 := by simp [H,zm,min_eq_left (ypos j hj)]
    have trim : (∑ i∈R,∑ j∈R,H i j)=(∑ i∈T,∑ j∈T,H i j) := by
      calc
        _ = ∑ i∈R,∑ j∈T,H i j := by
          apply Finset.sum_congr rfl;intro i hi
          simpa only [row i (Finset.mem_of_mem_erase hi),add_zero,R] using
            Finset.sum_erase_add T (H i) hm
        _ = _ := by
          have z : (∑ j∈T,H m j)=0 := Finset.sum_eq_zero (fun j hj=>col j hj)
          simpa only [R,z,add_zero] using Finset.sum_erase_add T (fun i=>∑ j∈T,H i j) hm
    change 0≤∑ i∈R,∑ j∈R,H i j at reduced
    rw [trim] at reduced
    have expand (i j) : w i*w j*(K i j*min (x i) (x j))=
        w i*w j*K i j*x m+H i j := by
      have eq : min (x i) (x j)=x m+min (y i) (y j) := by
        dsimp [y];rcases le_total (x i) (x j) with le|le <;> simp [le,sub_le_sub_right le]
      rw [eq];unfold H;ring
    simp_rw [expand]
    simp only [Finset.sum_add_distrib,←Finset.sum_mul]
    exact add_nonneg (mul_nonneg (hk T w) (good m hm)) reduced

def falling (u : ℝ) := (1-u)*Real.exp u
def rising (u : ℝ) := u*Real.exp (-u)

theorem falling_antitone : AntitoneOn falling (Icc 0 1) := by
  intro u hu v hv uv
  have e := Real.add_one_le_exp (u-v)
  have g := mul_le_mul_of_nonneg_right e (sub_nonneg.mpr hu.2)
  have small : 1-v≤Real.exp (u-v)*(1-u) := by nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr uv)]
  have bound := mul_le_mul_of_nonneg_left small (Real.exp_pos v).le
  have id : Real.exp v*Real.exp (u-v)=Real.exp u := by rw [←Real.exp_add];congr 1;ring
  unfold falling
  nlinarith only [bound,congrArg (fun z : ℝ=>z*(1-u)) id]

theorem rising_monotone : MonotoneOn rising (Icc 0 1) := by
  intro u hu v hv uv
  have e := Real.add_one_le_exp (u-v)
  have g := mul_le_mul_of_nonneg_left e hv.1
  have small : u≤v*Real.exp (u-v) := by nlinarith [mul_nonneg (sub_nonneg.mpr hv.2) (sub_nonneg.mpr uv)]
  have bound := mul_le_mul_of_nonneg_right small (Real.exp_pos (-u)).le
  have id : Real.exp (u-v)*Real.exp (-u)=Real.exp (-v) := by rw [←Real.exp_add];congr 1;ring
  unfold rising
  nlinarith only [bound,congrArg (fun z : ℝ=>v*z) id]

theorem chain_min_formula (t u v : ℝ) (hu : u∈Icc 0 1) (hv : v∈Icc 0 1) :
    chain t u v=Real.exp (-t)*(min (falling u) (falling v)+
      Real.exp u*Real.exp v*min (rising u) (rising v)) := by
  have forward {a b : ℝ} (ha : a∈Icc 0 1) (hb : b∈Icc 0 1) (le : a≤b) :
      chain t a b=Real.exp (-t)*(min (falling a) (falling b)+
        Real.exp a*Real.exp b*min (rising a) (rising b)) := by
    rw [min_eq_right (falling_antitone ha hb le),min_eq_left (rising_monotone ha hb le)]
    simp only [chain,max_eq_right le,abs_of_nonpos (sub_nonpos.mpr le),falling,rising,Real.exp_sub,Real.exp_neg]
    have ea := (Real.exp_pos a).ne';have et := (Real.exp_pos t).ne'
    field_simp;ring
  rcases le_total u v with h|h
  · exact forward hu hv h
  · rw [chain_symm,min_comm (falling u),min_comm (rising u),mul_comm (Real.exp u) (Real.exp v)]
    exact forward hv hu h

/-- A whole or partial round on any nested family preserves positive
semidefiniteness when paired entrywise with a previous-round kernel. -/
theorem chain_schur {ι : Type*} (K : ι → ι → ℝ) (hk : KernelPSD K) (t : ℝ) (u : ι → ℝ)
    (hu : ∀ i, u i∈Icc 0 1) : KernelPSD (fun i j=>K i j*chain t (u i) (u j)) := by
  intro S w
  have first := min_schur K hk (u:=fun i=>falling (u i))
    (fun i=>mul_nonneg (sub_nonneg.mpr (hu i).2) (Real.exp_pos _).le) S w
  have second := min_schur K hk (u:=fun i=>rising (u i))
    (fun i=>mul_nonneg (hu i).1 (Real.exp_pos _).le) S (fun i=>w i*Real.exp (u i))
  have eq (i j) : w i*w j*(K i j*chain t (u i) (u j)) =
      (w i*w j*(K i j*min (falling (u i)) (falling (u j)))+
       (w i*Real.exp (u i))*(w j*Real.exp (u j))*(K i j*min (rising (u i)) (rising (u j))))*Real.exp (-t) := by
    rw [chain_min_formula t _ _ (hu i) (hu j)];ring
  simp_rw [eq]
  simp only [←Finset.sum_mul,Finset.sum_add_distrib]
  exact mul_nonneg (add_nonneg first second) (Real.exp_pos _).le

theorem chain_psd {ι : Type*} [Fintype ι] (w u : ι → ℝ) (hu : ∀ i,u i∈Icc 0 1) (t : ℝ) :
    0≤∑ i,∑ j,w i*w j*((1-|u i-u j|)*Real.exp (max (u i) (u j)-t)) := by
  simpa only [one_mul,chain] using chain_schur _ constant_psd t u hu Finset.univ w

end
end RendezvousChain
