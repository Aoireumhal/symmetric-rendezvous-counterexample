module

public import ReplyWord
public import Mathlib.Data.Finset.Sort

/-! Realize every finite subset of marked physical time slots as an
ordered response. Neither the relative positions nor the lengths of
runs of waiting slots have to be supplied separately. -/
public section
namespace RendezvousReply
open Finset
noncomputable section

@[expose] def before {m : ℕ} (A : Finset (Fin m)) (t : ℕ) := (A.filter fun i ↦ i.val<t).card
@[expose] def wordClock {m : ℕ} (A : Finset (Fin m)) (t : ℕ) : ℝ := (before A t:ℝ)/m

theorem before_full {m} (A : Finset (Fin m)) : before A m=A.card := by
  simp [before,Fin.isLt]

theorem before_mono {m} (A : Finset (Fin m)) : Monotone (before A) := by
  intro t u h; apply card_le_card; intro i hi
  exact mem_filter.2 ⟨(mem_filter.1 hi).1,lt_of_lt_of_le (mem_filter.1 hi).2 h⟩

theorem before_succ {m} (A : Finset (Fin m)) (i : Fin m) :
    before A (i.val+1)=before A i.val+if i∈A then 1 else 0 := by
  by_cases h : i∈A
  · have eq : A.filter (fun j : Fin m ↦ j.val < i.val+1)=insert i (A.filter fun j : Fin m ↦ j.val < i.val) := by
      ext j; simp only [mem_filter,mem_insert]
      constructor
      · rintro ⟨hj,hl⟩; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hl) with lt|eq
        · exact Or.inr ⟨hj,lt⟩
        · exact Or.inl (Fin.ext eq)
      · rintro (rfl|⟨hj,hl⟩)
        · exact ⟨h,Nat.lt_succ_self _⟩
        · exact ⟨hj,Nat.lt_succ_of_lt hl⟩
    unfold before; rw [eq,card_insert_of_notMem (by simp)]; simp [h]
  · have eq : A.filter (fun j : Fin m ↦ j.val < i.val+1)=A.filter fun j : Fin m ↦ j.val < i.val := by
      ext j; simp only [mem_filter]; constructor
      · rintro ⟨hj,hl⟩; refine ⟨hj,?_⟩
        exact lt_of_le_of_ne (Nat.le_of_lt_succ hl) (fun hh ↦ h ((Fin.ext hh) ▸ hj))
      · rintro ⟨hj,hl⟩; exact ⟨hj,Nat.lt_succ_of_lt hl⟩
    unfold before; rw [eq]; simp [h]

private theorem rank_before {m} (A : Finset (Fin m)) (j : Fin A.card) :
    before A ((A.orderEmbOfFin rfl j).val)=j.val := by
  let g:= A.orderEmbOfFin rfl
  have hh : A.filter (fun i ↦ i.val<(g j).val)=(Iio j).image g := by
    ext i; constructor
    · intro hi
      have hr := (mem_filter.1 hi).1
      have ran : i∈Set.range g := by rw [Finset.range_orderEmbOfFin]; exact hr
      obtain ⟨k,rfl⟩ := ran
      exact mem_image.2 ⟨k,mem_Iio.2 (g.lt_iff_lt.mp (mem_filter.1 hi).2),rfl⟩
    · intro hi; obtain ⟨k,hk,rfl⟩ := mem_image.1 hi
      exact mem_filter.2 ⟨A.orderEmbOfFin_mem rfl k,g.lt_iff_lt.mpr (mem_Iio.mp hk)⟩
  unfold before; change (A.filter fun i ↦ i.val<(g j).val).card=_
  rw [hh,card_image_of_injective _ g.injective]; simp

/-- The left-endpoint discrete survival sum of any marked word always
pays its initial equilibrium potential after crediting the final one. -/
theorem any_word_bellman {m : ℕ} (hm : 0<m) (A : Finset (Fin m)) (s : Parameters)
    {a : ℝ} (ha : a∈Set.Ioc (0:ℝ) 1) :
    s.c*a≤(∑ i : Fin m,(1/(m:ℝ))*clockSurvival s a (wordClock Aᶜ i.val) (wordClock A i.val))+
      potentialAfter s a (wordClock Aᶜ m) := by
  let g:=A.orderEmbOfFin rfl
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hδ : (0:ℝ)≤1/m := by positivity
  have wf (B : Finset (Fin m)) : wordClock B m=(B.card:ℝ)/m := by rw [wordClock,before_full]
  have mono (B : Finset (Fin m)) : Monotone (wordClock B) := fun _ _ htt ↦
    div_le_div_of_nonneg_right (by exact_mod_cast before_mono B htt) hm'.le
  have unit (B : Finset (Fin m)) (t : ℕ) : wordClock B t∈Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg (Nat.cast_nonneg _) hm'.le,(div_le_one hm').2 (by
      exact_mod_cast (show before B t≤m by simpa [before] using card_le_univ (B.filter fun i : Fin m ↦ i.val<t)))⟩
  have wh : (A.card:ℝ)*(1/(m:ℝ))=1-wordClock Aᶜ m := by
    have h : (A.card:ℝ)+(Aᶜ.card:ℝ)=(m:ℝ) := by exact_mod_cast (show A.card+Aᶜ.card=m by simpa using A.card_add_card_compl)
    rw [wf]; field_simp; linarith only [h]
  have rank (j : Fin A.card) : wordClock A (g j).val=(j.val:ℝ)*(1/m) := by
    rw [wordClock,rank_before]; ring
  have step (B : Finset (Fin m)) (i : Fin m) : wordClock B (i.val+1)=
      wordClock B i.val+(if i∈B then (1/(m:ℝ)) else 0) := by
    unfold wordClock; rw [before_succ]; split <;> rename_i h <;> simp [h,add_div]
  have middle := discrete_round_area s ha hδ (wordClock Aᶜ) (wordClock A)
    (by simp [wordClock,before]) (by rw [wf]; simpa only [←div_eq_mul_one_div] using wh) (fun i ↦ (unit A i.val).2) g.toEmbedding
    (fun j ↦ by
      have hj : g j∈A := A.orderEmbOfFin_mem rfl j
      simpa only [step,g,RelEmbedding.coe_toEmbedding,Finset.mem_compl, hj,not_true_eq_false,
        ite_false,add_zero,ite_true, true_and] using rank j)
    (fun i hn ↦ by
      have hi : i∉A := by
        intro h; have ran : i∈Set.range g := by rw [Finset.range_orderEmbOfFin]; exact h
        obtain ⟨j,hj⟩ := ran; exact hn j hj
      simp [step,hi])
  have order : Monotone (fun j : Fin A.card ↦ wordClock Aᶜ (g j).val) :=
    fun i j hij ↦ mono _ (g.monotone hij)
  have rg (j : Fin A.card) : wordClock Aᶜ (g j).val∈Set.Icc 0 (wordClock Aᶜ m) :=
    ⟨(unit _ _).1,mono _ (g j).isLt.le⟩
  have bound := arbitrary_order_bellman s ha (unit _ _) hδ wh _ order rg
  exact bound.trans (add_le_add_left middle _)

end
end RendezvousReply
