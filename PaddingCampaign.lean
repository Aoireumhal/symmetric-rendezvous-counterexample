module
public import CampaignRenewal
public import GridBridge
import all GridBridge
/-! Insert a dummy location into both private labels. Decomposing a uniform
permutation into a smaller permutation and one uniform marked label changes
the outcome of an arbitrary prefix only if that marker erases a meeting. -/
@[expose] public section
namespace RendezvousCampaign
open Finset Rendezvous
noncomputable section

def padWord {n t : ℕ} (x : Prefix n t) : Prefix (n+1) t := fun i => (x i).succ

/-- The additive price of a dummy label is at most one over the new number
of locations, independently of the prefix length or its two routes. -/
theorem pad_miss {n duration} (x y : Prefix n (duration+2)) (h : ℕ) :
    campaignMiss (padWord x) (padWord y) h ≤ campaignMiss x y h + 1/((n:ℝ)+3) := by
  classical
  let Old := Renaming n
  let New := Location (n+1)
  let miss (e : Old) : Prop := ∀ i : Fin (duration+2), i.val<h → x i≠e (y i)
  let mark (e : Old) : New :=
    if hit : ∃ i : Fin (duration+2), i.val<h ∧ x i=e (y i)
    then (x (Classical.choose hit)).succ else 0
  let base (p : New × Old) := miss p.2
  let erased (p : New × Old) := p.1=mark p.2
  let big (p : New × Old) : Prop :=
    ∀ i : Fin (duration+2), i.val<h → (x i).succ≠Equiv.Perm.decomposeFin.symm p (y i).succ
  have cmp : campaignMiss (padWord x) (padWord y) h=prob big := by
    unfold campaignMiss
    apply prob_congr Equiv.Perm.decomposeFin
    intro π
    simp [big,padWord]
  have inclusion (p : New × Old) (avoid : big p) : base p ∨ erased p := by
    by_cases H : ∃ i : Fin (duration+2),i.val<h ∧ x i=p.2 (y i)
    · right
      let i := Classical.choose H
      have hi : i.val<h ∧ x i=p.2 (y i) := Classical.choose_spec H
      change p.1=mark p.2
      simp only [mark,dif_pos H]
      by_contra unequal
      have bad := avoid i hi.1
      rw [show p=(p.1,p.2) from rfl,Equiv.Perm.decomposeFin_symm_apply_succ,←hi.2,
        Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (Ne.symm unequal)] at bad
      exact bad rfl
    · left
      exact fun i lt eq => H ⟨i,lt,eq⟩
  have pBase : prob base=campaignMiss x y h := by
    have eq (p : New × Old) : base p ↔ True ∧ miss p.2 := by simp [base]
    rw [prob_congr (Equiv.refl _) (q:=fun p : New×Old => True ∧ miss p.2) eq,prob_prod (fun _ : New => True) miss]
    unfold prob; simp [Nat.card_eq_fintype_card,campaignMiss,miss,prob,Old]
  have pMark : prob erased=1/((n:ℝ)+3) := by
    let eqv : {p : New×Old // erased p} ≃ Old :=
      { toFun := fun p => p.val.2
        invFun := fun e => ⟨(mark e,e),rfl⟩
        left_inv := fun p => Subtype.ext (Prod.ext p.property.symm rfl)
        right_inv := fun _ => rfl }
    unfold prob
    rw [Nat.card_congr eqv,Nat.card_prod]
    have sz : Nat.card New=n+3 := by simp [New,Location,Nat.card_eq_fintype_card]
    have den : 0<(Nat.card Old:ℝ) := by exact_mod_cast Nat.card_pos
    rw [sz];push_cast
    field_simp
  rw [cmp,←pBase,←pMark]
  exact (Rendezvous.prob_mono inclusion).trans (Rendezvous.prob_union base erased)


/-- Extending a private route distribution likewise costs at most a single
marked point, regardless of the length of the period. -/
theorem pad_period {n duration} {A : Type*} [Fintype A]
    (route : A → Prefix n (duration+2)) (w : A → ℝ) (hw : ∀a,0≤w a)
    (total : ∑ a,w a=1) (h : ℕ) :
    periodMiss (fun a => padWord (route a)) w h ≤ periodMiss route w h + 1/((n:ℝ)+3) := by
  have lift := sum_le_sum (s:=univ) (fun a _ => sum_le_sum (s:=univ) (fun b _ =>
    mul_le_mul_of_nonneg_left (pad_miss (route a) (route b) h) (mul_nonneg (hw a) (hw b))))
  simp only [mul_add,sum_add_distrib,←sum_mul,←mul_sum,total,mul_one,one_mul] at lift
  exact lift

/-- The three consecutive physical graph sizes covered by a base protocol. -/
def extendedWord {n dur : ℕ} (r : ℕ) (x : Prefix n dur) : Prefix (n+r) dur :=
  match r with
  | 0 => x
  | r+1 => padWord (extendedWord r x)

theorem extended_period {n duration} {A : Type*} [Fintype A]
    (route : A → Prefix n (duration+2)) (w : A → ℝ) (hw : ∀a,0≤w a)
    (total : ∑ a,w a=1) (r h : ℕ) :
    periodMiss (fun a => extendedWord r (route a)) w h ≤
        periodMiss route w h + (r:ℝ)/((n:ℝ)+2) := by
  induction r with
  | zero => simp only [extendedWord,Nat.cast_zero,zero_div,add_zero,le_refl]
  | succ r ih =>
    have next := pad_period (fun a => extendedWord r (route a)) w hw total h
    have per : 1/(((n+r:ℕ):ℝ)+3) ≤ 1/((n:ℝ)+2) := by
      apply one_div_le_one_div_of_le (by positivity);push_cast;linarith
    change periodMiss (fun a => padWord (extendedWord r (route a))) w h ≤ _
    push_cast
    calc
      _ ≤ _ := next
      _ ≤ _ := add_le_add ih per
      _ = _ := by ring

end
end RendezvousCampaign
