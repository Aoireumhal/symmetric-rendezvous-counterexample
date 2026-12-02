module
public import EpochUncross
import all Deterministic
import all Paths
import all ReplyPath

/-! One joint pair of full-epoch labels works simultaneously in every
prefix of a pair of actual schedules, with no changes of tag at truncation. -/
public section
namespace RendezvousEpoch
open Finset Rendezvous RendezvousPaths RendezvousHeavy RendezvousScale RendezvousReply RendezvousSubmod
noncomputable section

@[expose] def tagged {N T} (x : Fin T→Fin N) (R : Finset (Fin N)) := univ.filter (fun i ↦ x i∈R)
@[expose] def gateFactor {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) :=
  max 0 (1-mass N (tagged x R∩(tagged y C)ᶜ))*max 0 (1-mass N (tagged y C∩(tagged x R)ᶜ))
private theorem masked_row {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) :
    (∑ r : R,(rowStars (board x y) C r.val).card)≤(tagged x R∩(tagged y C)ᶜ).card :=by
  have h:=(sum_le_sum (s:=(univ:Finset R)) (fun r _ ↦ RendezvousPaths.star_rows_one x y C r.val)).trans_eq
    (RendezvousPaths.count_directions x y R C)
  have eq : tagged x R∩(tagged y C)ᶜ=univ.filter (fun i ↦ x i∈R ∧ y i∉C) :=by ext; simp [tagged]
  rwa [eq,card_filter]
private theorem masked_col {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) :
    (∑ c : C,(colStars (board x y) R c.val).card)≤(tagged y C∩(tagged x R)ᶜ).card :=by
  have h:=(sum_le_sum (s:=(univ:Finset C)) (fun r _ ↦ RendezvousPaths.star_cols_one x y R r.val)).trans_eq
    (RendezvousPaths.count_directions y x C R)
  have eq : tagged y C∩(tagged x R)ᶜ=univ.filter (fun i ↦ y i∈C ∧ x i∉R) :=by ext; simp [tagged]
  rwa [eq,card_filter]
private theorem actual_gate {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) :
    gateFactor x y R C≤
      max 0 (1-(∑ r : R,(rowStars (board x y) C r.val).card:ℕ)/(N:ℝ))*
      max 0 (1-(∑ c : C,(colStars (board x y) R c.val).card:ℕ)/(N:ℝ)) :=by
  unfold gateFactor mass
  apply mul_le_mul (max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast masked_row x y R C) (by positivity)) _))
    (max_le_max_left _ (sub_le_sub_left (div_le_div_of_nonneg_right (by exact_mod_cast masked_col x y R C) (by positivity)) _))
    (le_max_left ..) (le_max_left ..)
private theorem gate_unit {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) : 0≤gateFactor x y R C ∧ gateFactor x y R C≤1 :=by
  have cap (A : Finset (Fin T)) : max 0 (1-mass N A)≤1:=by apply max_le (by norm_num); linarith only [mass_nonneg (Nat.cast_nonneg N) A]
  exact ⟨mul_nonneg (le_max_left ..) (le_max_left ..),(mul_le_mul (cap _) (cap _) (le_max_left ..) (by norm_num)).trans_eq (one_mul _)⟩

private theorem fixed_lower {n T J L : ℕ} (x y : Prefix n T) (R C : Finset (Fin (n+2))) (hT : T≤4*(n+2))
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3)
    (hsR : R.card≤32*L) (hsC : C.card≤32*L)
    (hr : ∀ r∉R,count x r≤(L+1)^2) (hc : ∀ c∉C,count y c≤(L+1)^2)
    (hJ : J≤T) (hlight : ((board x y).filter (fun z ↦ z.1∉R ∧ z.2∉C)).card≤J) :
    Real.exp (-((J:ℝ)/(n+2:ℕ)))*gateFactor x y R C-5000/(L:ℝ) ≤
      prob (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) := by
  let N := n+2
  let s := R.card+C.card
  let K := N-s
  let D := (L+1)^2
  let B := board x y
  have hsize : s≤64*L := Nat.add_le_add hsR hsC |>.trans (by omega)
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
  have hb := board_lower_light B R C (D:=D)
    (fun r h ↦ (row_card x y r).trans (hr r h)) (fun c h ↦ (column_card x y c).trans (hc c h)) hK hlight
  have hscale := loss (N:=(N:ℝ)) (K:=(K:ℝ)) (T:=(J:ℝ)) (s:=(s:ℝ)) (D:=(D:ℝ))
    (m:=(J:ℝ)) (L:=(L:ℝ)) (p:=gateFactor x y R C)
    (by exact_mod_cast (show 1≤L by omega)) (by exact_mod_cast hlo) (by exact_mod_cast hK)
    (Nat.cast_nonneg _) (by exact_mod_cast hsize) (by exact_mod_cast htotal) (by exact_mod_cast hhalf)
    (Nat.cast_nonneg _) (by exact_mod_cast hD) (Nat.cast_nonneg _) (le_refl _)
    (by exact_mod_cast hJ.trans hT) (gate_unit x y R C).1 (gate_unit x y R C).2
  have hround : ((K-1:ℕ):ℝ)=(K:ℝ)-1 := by rw [Nat.cast_sub (by omega : 1≤K)]; norm_num
  have hstar := sub_le_sub_right (actual_gate x y R C) ((s:ℝ)^2/N)
  have he := mul_le_mul_of_nonneg_left hstar (le_max_left 0 (Real.exp (-(J:ℝ)/K)-((1+2*(D:ℝ))/K+J/((K:ℝ)*(K-1:ℕ)))))
  rw [← hround] at hscale
  have hfinal := (hscale.trans he).trans hb
  rw [show (fun π : Renaming n ↦ ∀ i, x i≠π (y i)) = (fun π ↦ ∀ z∈B,z.1≠π z.2) by
    funext π; exact propext (board_avoids x y π).symm]
  simpa only [neg_div,Function.comp_apply] using hfinal

private theorem cost_fixed {n T} (x y : Prefix n T) (R C : Finset (Fin (n+2))) (hT : T≤n+2) :
    cost (n+2:ℕ) ((T:ℝ)/(n+2:ℕ)) (tagged x R) (tagged y C) =
      Real.exp (-(((tagged x R)ᶜ∩(tagged y C)ᶜ).card:ℝ)/(n+2:ℕ))*gateFactor x y R C := by
  let N : ℝ := (n+2:ℕ)
  let X := tagged x R
  let Y := tagged y C
  have hN : 0<N := by dsimp [N]; positivity
  have full : mass N (univ : Finset (Fin T))=(T:ℝ)/N := by simp [mass]
  have one (A : Finset (Fin T)) : mass N A≤1 := by
    apply (mass_mono hN.le (subset_univ A)).trans; rw [full]
    exact (div_le_one hN).2 (by dsimp only [N]; exact_mod_cast hT)
  have hX := parts N X Y
  have hY := parts N Y X
  rw [inter_comm Y X] at hY
  have hC := parts N (univ : Finset (Fin T)) Y
  simp only [univ_inter,full] at hC
  have hD := parts N Yᶜ X
  rw [inter_comm Yᶜ X,inter_comm Yᶜ Xᶜ] at hD
  unfold gateFactor cost
  change (1-mass N Y+mass N (X∩Y))*(1-mass N X+mass N (X∩Y))*Real.exp (_) =
    Real.exp (-( ((Xᶜ∩Yᶜ).card:ℝ))/N)*(max 0 (1-mass N (X∩Yᶜ))*max 0 (1-mass N (Y∩Xᶜ)))
  rw [max_eq_right (sub_nonneg.mpr (one _)),max_eq_right (sub_nonneg.mpr (one _))]
  have hclock : mass N X+mass N Y-mass N (X∩Y)-(T:ℝ)/N = -(((Xᶜ∩Yᶜ).card:ℝ))/N := by
    rw [neg_div]; change _ = -mass N (Xᶜ∩Yᶜ)
    linarith only [hX,hC,hD]
  rw [hclock,show 1-mass N Y+mass N (X∩Y)=1-mass N (Y∩Xᶜ) by linarith only [hY],
    show 1-mass N X+mass N (X∩Y)=1-mass N (X∩Yᶜ) by linarith only [hX]]
  ring


private theorem fixed_light {N T} (x y : Fin T→Fin N) (R C : Finset (Fin N)) :
    ((board x y).filter (fun z ↦ z.1∉R ∧ z.2∉C)).card≤((tagged x R)ᶜ∩(tagged y C)ᶜ).card :=by
  apply (card_le_card (t:=((tagged x R)ᶜ∩(tagged y C)ᶜ).image (fun i ↦ (x i,y i))) ?_).trans card_image_le
  intro z hz; obtain ⟨hb,hx,hy⟩:=mem_filter.1 hz
  obtain ⟨i,_,rfl⟩:=mem_image.1 hb
  exact mem_image.2 ⟨i,by simpa [tagged] using And.intro hx hy,rfl⟩

theorem full_tags {n T L} (x y : Fin (n+2)→Fin (n+2)) (f : Fin T↪Fin (n+2))
    (ht : T≤n+2) (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    cost (n+2:ℕ) ((T:ℝ)/(n+2:ℕ)) (tagged (x∘f) (heavy x)) (tagged (y∘f) (heavy y))-5000/L ≤
      prob (fun π : Renaming n ↦ ∀ i,x (f i)≠π (y (f i))) :=by
  have sx:=RendezvousPaths.heavy_card x (by omega) hL hlo hhi
  have sy:=RendezvousPaths.heavy_card y (by omega) hL hlo hhi
  have h:=fixed_lower (x∘f) (y∘f) (heavy x) (heavy y) (by omega) hL hlo hhi sx sy
    (fun r hh ↦ (RendezvousReply.mono_count x f r).trans ((degree_shell x hlo hhi).1 r hh))
    (fun r hh ↦ (RendezvousReply.mono_count y f r).trans ((degree_shell y hlo hhi).1 r hh))
    (show ((tagged (x∘f) (heavy x))ᶜ∩(tagged (y∘f) (heavy y))ᶜ).card≤T by simpa using card_le_univ ((tagged (x∘f) (heavy x))ᶜ∩(tagged (y∘f) (heavy y))ᶜ)) (fixed_light ..)
  rw [cost_fixed _ _ _ _ ht]; simpa only [neg_div,Function.comp_apply] using h


@[expose] def within {n} (x y : Fin (n+2)→Fin (n+2)) (j : ℕ) :=
    prob (fun π : Renaming n ↦ ∀ i∈prefixSlots j,x i≠π (y i))

private theorem cost_map {U N} (D t : ℝ) (f : Fin U↪Fin N) (A B : Finset (Fin U)) :
    cost D t (A.map f) (B.map f)=cost D t A B :=by simp [cost,mass,←map_inter]

private theorem tags_map {N t} (ht : t≤N) (x : Fin N→Fin N) (R : Finset (Fin N)) :
    (tagged (x∘Fin.castLEEmb ht) R).map (Fin.castLEEmb ht)=clip (tagged x R) t :=by
  ext i; constructor
  · intro hi; obtain ⟨j,hj,rfl⟩:=mem_map.1 hi
    exact mem_inter.2 ⟨mem_filter.2 ⟨mem_univ _,(mem_filter.1 hj).2⟩,mem_filter.2 ⟨mem_univ _,j.isLt⟩⟩
  · intro hi; obtain ⟨hh,hp⟩:=mem_inter.1 hi
    let j : Fin t:=⟨i.val,(mem_filter.1 hp).2⟩
    exact mem_map.2 ⟨j,mem_filter.2 ⟨mem_univ _,(mem_filter.1 hh).2⟩,Fin.ext rfl⟩

theorem fixed_prefix {n j L} (x y : Fin (n+2)→Fin (n+2)) (ht : j≤n+2)
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    term j (waitSlots x) (waitSlots y)-5000/L≤within x y j :=by
  let f:=Fin.castLEEmb ht
  have eq (π : Renaming n) : (∀ i,x (f i)≠π (y (f i)))↔∀ i∈prefixSlots j,x i≠π (y i):=by
    constructor
    · intro h i hi; exact h ⟨i.val,(mem_filter.1 hi).2⟩
    · intro h i; exact h (f i) (mem_filter.2 ⟨mem_univ _,i.isLt⟩)
  have hh:=full_tags x y f ht hL hlo hhi
  simp_rw [eq] at hh
  unfold term
  change cost (n+2:ℕ) ((j:ℝ)/(n+2:ℕ)) (clip (tagged x (heavy x)) j) (clip (tagged y (heavy y)) j)-_≤_
  rw [←tags_map ht x,←tags_map ht y,cost_map]
  exact hh

end
end RendezvousEpoch
