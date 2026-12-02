module

public import PhysicalMean

/-! The actual finite game against the fixed-home Anderson–Weber player.
The opponent's previous role is disclosed at each node. Conditional
tour probabilities and posterior changes under a wait use finite sets. -/
public section
namespace RendezvousReply
open Finset
noncomputable section

inductive GameTree (n : ℕ) : ℕ → Type where
  | leaf : GameTree n 0
  | node {k} (x : Fin (n+2)→Fin (n+2)) (afterWait afterTour : GameTree n k) : GameTree n (k+1)

@[expose] def GameTree.unsafe {n k} : GameTree n k→Finset (Fin (n+2))
  | .leaf => ∅
  | .node x w t => RendezvousPaths.heavy x∪(w.unsafe∪t.unsafe)

@[expose] def GameTree.value {n k} (s : Parameters) (b : Fin (n+2)) : GameTree n k → ℝ
  | .leaf => 0
  | .node x w t => realCost s x b+
      s.p*(waitSurv x b (n+1)*w.value s b)+s.q*(tourSurv x b (n+1)*t.value s b)

theorem game_value_range {n k} (s : Parameters) (b : Fin (n+2)) (T : GameTree n k) :
    T.value s b∈Set.Icc (0:ℝ) (k:ℝ) := by
  induction T with
  | leaf => simp [GameTree.value]
  | @node k x w t iw it =>
    have h₁:=wait_unit x b (n+1)
    have h₂:=tour_unit x b (n+1)
    have hp := cost_unit s x b
    have wpos := mul_nonneg h₁.1 iw.1
    have tpos := mul_nonneg h₂.1 it.1
    have wmax := (mul_le_mul_of_nonneg_right h₁.2 iw.1).trans (by simpa using iw.2)
    have tmax := (mul_le_mul_of_nonneg_right h₂.2 it.1).trans (by simpa using it.2)
    dsimp [GameTree.value]; constructor
    · exact add_nonneg (add_nonneg hp.1 (mul_nonneg s.pos wpos)) (mul_nonneg s.qpos tpos)
    · rw [Nat.cast_succ]
      nlinarith only [hp.2,mul_le_mul_of_nonneg_left wmax s.pos,mul_le_mul_of_nonneg_left tmax s.qpos,congrArg (·*(k:ℝ)) s.pq]

private theorem end_tour {n L} (x : Fin (n+2)→Fin (n+2)) (b : Fin (n+2))
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3) :
    let U:=wordClock (waitSlots x)ᶜ (n+2)
    U*Real.exp (-U)-pathError n L ≤ tourSurv x b (n+1) := by
  let A:= waitSlots x
  have h := physical_tour_clock x b (le_refl (n+1)) hL hlo hhi
  let u:=wordClock Aᶜ (n+1)
  let w:=wordClock A (n+1)
  let U:=wordClock Aᶜ (n+2)
  have endsum : wordClock A (n+2)+U=1 := by
    have h:=wordClock_split (m:=n+2) (t:=n+2) (le_refl _) A
    rw [div_self (by positivity)] at h; exact h
  have hW : U≤1-w := by linarith only [endsum,wordClock_mono A (by omega : n+1≤n+2)]
  have hE : Real.exp (-U)≤Real.exp (-u) :=
    Real.exp_le_exp.mpr (neg_le_neg (wordClock_mono Aᶜ (by omega : n+1≤n+2)))
  have grow := mul_le_mul hW hE (Real.exp_pos _).le (by linarith only [(wordClock_unit (by omega : 0<n+2) A (n+1)).2] : 0≤1-w)
  dsimp only
  change (1-w)*Real.exp (-u)-_-_≤_ at h
  change U*Real.exp (-U)-pathError n L≤_
  dsimp [pathError]; linarith only [h,grow]

private theorem averaged_tour {n k} (s : Parameters) (x : Fin (n+2)→Fin (n+2))
    (V : Finset (Fin (n+2))) (hV : 0<V.card) (T : GameTree n k) {z ε : ℝ} (hε : 0≤ε)
    (h : ∀ b,z-ε≤tourSurv x b (n+1)) :
    z*homeMean V (fun b ↦ T.value s b)-ε*k≤
      homeMean V (fun b ↦ tourSurv x b (n+1)*T.value s b) := by
  have hh (b : Fin (n+2)) : z*T.value s b+(-ε*k)≤tourSurv x b (n+1)*T.value s b := by
    have hv:=game_value_range s b T
    nlinarith only [mul_le_mul_of_nonneg_right (h b) hv.1,mul_le_mul_of_nonneg_left hv.2 hε]
  have hav := mean_mono V (fun b _ ↦ hh b)
  rw [mean_add,mean_smul,mean_const _ hV] at hav
  linarith only [hav]

private theorem core_bellman (s : Parameters) {a u a' δ ε cost wa ta k : ℝ}
    (ha : a∈Set.Ioc (0:ℝ) 1) (hu : u∈Set.Icc (0:ℝ) 1)
    (hrem : a'∈Set.Icc (max 0 (a-u)) a) (hδ : 0≤δ) (hε : 0≤ε) (hk : 0≤k)
    (v : ℝ) (hv : 0≤v)
    (pay : s.c*a≤cost+(ε+δ)+potentialAfter s a u)
    (wait : s.c*a'-v≤wa) (tour : s.c*a-v≤ta) :
    s.c*a-(attenuation s*v+(k+1)*ε+δ) ≤
      cost+s.p*(a'/a)*wa+s.q*(u*Real.exp (-u)*ta-ε*k) := by
  have hc : 0≤s.c := by linarith [s.low]
  have ra : a'/a∈Set.Icc (0:ℝ) 1 := ⟨div_nonneg ((le_max_left ..).trans hrem.1) ha.1.le,(div_le_one ha.1).2 hrem.2⟩
  have fu : u*Real.exp (-u)∈Set.Icc (0:ℝ) (1/2) := by
    constructor
    · exact mul_nonneg hu.1 (Real.exp_pos _).le
    · rw [Real.exp_neg,←div_eq_mul_inv,div_le_iff₀ (Real.exp_pos _)]
      linarith only [Real.add_one_le_exp u,hu.2]
  have hwa := mul_le_mul_of_nonneg_left wait (mul_nonneg s.pos ra.1)
  have hta := mul_le_mul_of_nonneg_left tour (mul_nonneg s.qpos fu.1)
  have cont : s.p*(a'/a)+s.q*(u*Real.exp (-u))≤attenuation s := by
    unfold attenuation; linarith only [mul_le_mul_of_nonneg_left ra.2 s.pos,mul_le_mul_of_nonneg_left fu.2 s.qpos]
  have dlt := mul_le_mul_of_nonneg_right cont hv
  have inc := mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith only [(le_max_left 0 (a-u)),hrem.1]) hrem.1) (div_nonneg (mul_nonneg hc s.pos) ha.1.le)
  have qerr := mul_le_mul_of_nonneg_right (show s.q≤1 by linarith only [s.pq,s.pos]) (mul_nonneg hε hk)
  simp only [potentialAfter,div_eq_mul_inv] at hwa pay dlt inc ⊢
  nlinarith only [hwa,hta,pay,dlt,inc,qerr]

@[expose] def horizonLoss (s : Parameters) (n L : ℕ) : ℕ→ℝ
  | 0 => s.c
  | k+1 => attenuation s*horizonLoss s n L k+((k:ℝ)+1)*pathError n L+1/(n+2:ℕ)

theorem loss_nonneg (s : Parameters) (n L k : ℕ) : 0≤horizonLoss s n L k := by
  induction k with
  | zero => dsimp [horizonLoss]; linarith [s.low]
  | succ k ih =>
    have hη : 0≤attenuation s := by dsimp [attenuation]; linarith [s.pos,s.qpos]
    dsimp [horizonLoss,pathError]; positivity

/-- Genuine finite role-feedback tree and fresh nonhome tours. The initial
posterior can be any uniform subset that avoids every heavy home in this
response tree; its fraction appears in the starting potential. -/
theorem finite_response_lower {n k L} (s : Parameters) (T : GameTree n k)
    (hL : 16≤L) (hlo : L^3≤n+2) (hhi : n+2<(L+1)^3)
    (V : Finset (Fin (n+2))) (safe : Disjoint V T.unsafe) :
    s.c*((V.card:ℝ)/(n+2:ℕ))-horizonLoss s n L k≤homeMean V (fun b ↦ T.value s b) := by
  have hc : 0≤s.c := by linarith [s.low]
  have Npos : (0:ℝ)<(n+2:ℕ) := by positivity
  induction T generalizing V with
  | leaf =>
    have ra : (V.card:ℝ)/(n+2:ℕ)≤1 := (div_le_one Npos).2 (by exact_mod_cast (show V.card≤n+2 by simpa using card_le_univ V))
    simpa only [GameTree.value,homeMean,horizonLoss,sum_const_zero,zero_div,sub_nonpos,mul_one] using
      mul_le_mul_of_nonneg_left ra hc
  | @node k x w t iw it =>
    by_cases hV : 0<V.card
    case neg =>
      have he : V=∅ := card_eq_zero.mp (by omega)
      subst V; simpa [homeMean] using loss_nonneg s n L (k+1)
    case pos =>
      let N:=n+2
      let a : ℝ := (V.card:ℝ)/N
      let U:=wordClock (waitSlots x)ᶜ N
      let W:=remainingHomes x V (n+1)
      let a' : ℝ := (W.card:ℝ)/N
      let dlt : ℝ:=1/(N:ℝ)
      have hε : 0≤pathError n L := by dsimp [pathError]; positivity
      have d := disjoint_union_right.1 safe
      have kids := disjoint_union_right.1 d.2
      have sub : W ⊆ V := sdiff_subset
      have hs := Disjoint.mono_left sub kids.1
      have la := iw W hs
      have ra := it V kids.2
      have hW := lost_home_count x V d.1 (n+1)
      have prim := finite_area_mean s x V hV d.1 hL hlo hhi
      have ha : a∈Set.Ioc (0:ℝ) 1 := ⟨div_pos (by exact_mod_cast hV) Npos,(div_le_one Npos).2 (by exact_mod_cast (show V.card≤n+2 by simpa using card_le_univ V))⟩
      have hu := wordClock_unit (by omega : 0<n+2) (waitSlots x)ᶜ N
      have mono := wordClock_mono (waitSlots x)ᶜ (by omega : n+1≤n+2)
      have hrem : a'∈Set.Icc (max 0 (a-U)) a := by
        have count : (V.card:ℝ)≤W.card+(before (waitSlots x)ᶜ (n+1):ℝ) := by exact_mod_cast hW
        have hd := div_le_div_of_nonneg_right count Npos.le
        rw [add_div] at hd
        have hs : (W.card:ℝ)≤V.card := by exact_mod_cast card_le_card sub
        constructor
        · apply max_le (div_nonneg (Nat.cast_nonneg _) Npos.le)
          change a-U≤a'
          change a≤a'+wordClock (waitSlots x)ᶜ (n+1) at hd
          linarith only [hd,mono]
        · exact div_le_div_of_nonneg_right hs Npos.le
      have bell := any_word_bellman (by omega : 0<n+2) (waitSlots x) s ha
      have pay : s.c*a≤homeMean V (realCost s x)+(pathError n L+dlt)+potentialAfter s a U := by
        dsimp only at prim
        change _≤(∑ i : Fin N,dlt*clockSurvival s a (wordClock (waitSlots x)ᶜ i.val) (wordClock (waitSlots x) i.val))+potentialAfter s a U at bell
        change (∑ i : Fin N,dlt*clockSurvival s a (wordClock (waitSlots x)ᶜ i.val) (wordClock (waitSlots x) i.val))-_ -dlt≤_ at prim
        linarith only [bell,prim]
      have base := core_bellman s ha hu hrem (by dsimp [dlt]; positivity) hε (k:=(k:ℝ)) (Nat.cast_nonneg k)
        _ (loss_nonneg s n L k) pay la ra
      have endt := averaged_tour s x V hV t hε (fun b ↦ end_tour x b hL hlo hhi)
      have mul := mul_le_mul_of_nonneg_left endt s.qpos
      dsimp only [GameTree.value]
      rw [mean_add,mean_add,mean_smul,mean_smul,weighted_wait]
      have eq : a'/a=(W.card:ℝ)/V.card := div_div_div_cancel_right₀ Npos.ne' _ _
      rw [eq] at base
      change s.c*a-horizonLoss s n L (k+1)≤_
      rw [horizonLoss]
      linarith only [base,mul]

end
end RendezvousReply
