module

public import WordClock
public import ReplyPath

/-! The exact conditional nonhome tour, and the exact uniform candidate-home
wait law, compared with the two survival terms for a physical route. -/
public section
namespace RendezvousReply
open Finset Rendezvous RendezvousPaths
noncomputable section

@[expose] def prefixSlots {m : ℕ} (t : ℕ) : Finset (Fin m) := univ.filter fun i ↦ i.val<t
@[expose] def waitSlots {m : ℕ} (x : Fin m→Fin m) := univ.filter fun i ↦ x i∈heavy x
@[expose] def remainingHomes {m} (x : Fin m→Fin m) (V : Finset (Fin m)) (t : ℕ) :=
  V \ (prefixSlots t).image x
@[expose] def tourSurv {n} (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2)) (t : ℕ) :=
  prob (fun σ : {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b} ↦
    ∀ i∈prefixSlots t,x i≠σ.val i)

private theorem prefix_iso {m t : ℕ} (ht : t≤m) :
    (univ : Finset (Fin t)).image (Fin.castLEEmb ht)=prefixSlots t := by
  ext i; constructor
  · rintro h; obtain ⟨j,_,rfl⟩ := mem_image.1 h; exact mem_filter.2 ⟨mem_univ _,j.isLt⟩
  · intro h; exact mem_image.2 ⟨⟨i.val,(mem_filter.1 h).2⟩,mem_univ _,Fin.ext rfl⟩

private theorem split_before {m t : ℕ} (ht : t≤m) (A : Finset (Fin m)) :
    before A t+before Aᶜ t=t := by
  have eq (B : Finset (Fin m)) : B.filter (fun i ↦ i.val<t)=(prefixSlots t).filter (fun i ↦ i∈B) := by
    ext i; simp [prefixSlots,and_comm]
  have h := card_filter_add_card_filter_not (s:=prefixSlots (m:=m) t) (fun i ↦ i∈A)
  have hc : (prefixSlots (m:=m) t).card=t := by
    rw [←prefix_iso ht,card_image_of_injective _ (Fin.castLEEmb ht).injective]; simp
  unfold before; simp only [eq,mem_compl]; rwa [hc] at h

theorem wordClock_split {m t : ℕ} (ht : t≤m) (A : Finset (Fin m)) :
    wordClock A t+wordClock Aᶜ t=(t:ℝ)/m := by
  unfold wordClock; rw [←add_div]; congr 1; exact_mod_cast split_before ht A

theorem wordClock_unit {m : ℕ} (hm : 0<m) (A : Finset (Fin m)) (t : ℕ) :
    wordClock A t∈Set.Icc (0:ℝ) 1 :=
  ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
    (div_le_one (by exact_mod_cast hm : (0:ℝ)<m)).2 (by exact_mod_cast
      (show before A t≤m by simpa [before] using card_le_univ (A.filter fun i : Fin m ↦ i.val<t)))⟩

theorem wordClock_mono {m : ℕ} (A : Finset (Fin m)) : Monotone (wordClock A) :=
  fun _ _ h ↦ div_le_div_of_nonneg_right (by exact_mod_cast before_mono A h) (Nat.cast_nonneg _)

private theorem marked_before {m t : ℕ} (ht : t≤m) (x : Fin m→Fin m) :
    marked (x∘(Fin.castLEEmb ht)) (heavy x)=before (waitSlots x) t := by
  let f:=Fin.castLEEmb ht
  have eq : (univ.filter (fun i : Fin t ↦ x (f i)∈heavy x)).image f=
      (waitSlots x).filter (fun i ↦ i.val<t) := by
    ext i; constructor
    · intro h; obtain ⟨j,hj,rfl⟩ := mem_image.1 h
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _,(mem_filter.1 hj).2⟩,j.isLt⟩
    · intro h
      let j : Fin t := ⟨i.val,(mem_filter.1 h).2⟩
      have hj : f j=i := Fin.ext rfl
      exact mem_image.2 ⟨j,mem_filter.2 ⟨mem_univ _,hj ▸ (mem_filter.1 (mem_filter.1 h).1).2⟩,hj⟩
  change (univ.filter (fun i : Fin t ↦ x (f i)∈heavy x)).card=_
  rw [←card_image_of_injective _ f.injective,eq]; rfl

/-- Uniformly in the candidate home, the exact finite tour pays the
marked-clock survival, with an explicit error independent of the route. -/
theorem physical_tour_clock {n L t : ℕ} (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2))
    (ht : t≤n+1) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    (1-wordClock (waitSlots x) t)*Real.exp (-wordClock (waitSlots x)ᶜ t)-
      5000/(L:ℝ)-1/(n+2:ℕ)≤tourSurv x b t := by
  have ht' : t≤n+2 := by omega
  let f:=Fin.castLEEmb ht'
  have skip : Fin.last (n+1)∉univ.image f := by
    rw [prefix_iso]; simp [prefixSlots,ht]
  have h := fixed_marks_conditional x f (Fin.last (n+1)) b skip (heavy x) (heavy_prefix x f)
    ht' hL hlo hhi
  dsimp only at h
  rw [marked_before] at h
  have he := wordClock_split ht' (waitSlots x)
  have hcast : (t:ℝ)≤(n+1:ℕ) := by exact_mod_cast ht
  have hp : (0:ℝ)<(n+1:ℕ) := by positivity
  have hp' : (0:ℝ)<(n+2:ℕ) := by positivity
  have err : (t:ℝ)/((n+2:ℕ)*(n+1:ℕ):ℝ) ≤ 1/(n+2:ℕ) := by
    rw [div_le_div_iff₀ (mul_pos hp' hp) hp']; nlinarith only [mul_le_mul_of_nonneg_left hcast hp'.le]
  have surv : tourSurv x b t=prob (fun σ : {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b} ↦
      ∀ i,x (f i)≠σ.val (f i)) := by
    unfold tourSurv; rw [←prefix_iso ht']; simp [f]
  rw [surv]
  change Real.exp (-((t:ℝ)/(n+2:ℕ)-wordClock (waitSlots x) t))*(1-wordClock (waitSlots x) t)-_-_≤_ at h
  rw [show (t:ℝ)/(n+2:ℕ)-wordClock (waitSlots x) t=wordClock (waitSlots x)ᶜ t by linarith only [he]] at h
  linarith only [h,err]

/-- The exact number of surviving possible homes for an opponent who
waited. Every excluded admitted home needs a separate light visit. -/
theorem lost_home_count {m} (x : Fin m→Fin m) (V : Finset (Fin m)) (d : Disjoint V (heavy x)) (t : ℕ) :
    V.card≤(remainingHomes x V t).card+before (waitSlots x)ᶜ t := by
  have hsub : V∩(prefixSlots t).image x ⊆ (((waitSlots x)ᶜ).filter fun i ↦ i.val<t).image x := by
    intro b hb; obtain ⟨hv,hh⟩ := mem_inter.1 hb
    obtain ⟨i,hi,rfl⟩ := mem_image.1 hh
    have hm : x i∉heavy x := disjoint_left.1 d hv
    exact mem_image.2 ⟨i,mem_filter.2 ⟨mem_compl.2 (fun h ↦ hm (mem_filter.1 h).2),(mem_filter.1 hi).2⟩,rfl⟩
  have hn := (card_le_card hsub).trans card_image_le
  have eq := card_sdiff_add_card_inter V ((prefixSlots t).image x)
  unfold remainingHomes before; omega

theorem wait_home_clock {m} (hm : 0<m) (x : Fin m→Fin m) (V : Finset (Fin m))
    (hv : 0<V.card) (d : Disjoint V (heavy x)) (t : ℕ) :
    max 0 (1-wordClock (waitSlots x)ᶜ t/((V.card:ℝ)/m))≤
      ((remainingHomes x V t).card:ℝ)/V.card := by
  have hm' : (0:ℝ)<m := by exact_mod_cast hm
  have hv' : (0:ℝ)<V.card := by exact_mod_cast hv
  have h := lost_home_count x V d t
  apply max_le (div_nonneg (Nat.cast_nonneg _) hv'.le)
  unfold wordClock
  rw [div_div_div_cancel_right₀ hm'.ne']
  apply (le_div_iff₀ hv').2
  have eq := div_mul_cancel₀ (before (waitSlots x)ᶜ t:ℝ) hv'.ne'
  have hh : (V.card:ℝ)≤(remainingHomes x V t).card+(before (waitSlots x)ᶜ t:ℝ) := by exact_mod_cast h
  linarith only [hh,eq]

end
end RendezvousReply
