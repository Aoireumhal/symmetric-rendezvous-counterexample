module

public import PhysicalLimit

/-! A deterministic stationary reply achieves the first-order constant, with
a uniformly randomized initial private label. The proof averages distinct
sites within each actual tour: every visited site has exactly one rank. -/
public section
namespace RendezvousReply
open Finset Rendezvous
noncomputable section

@[expose] def stay {n} (d : Fin (n+2)) : (k : ℕ)→GameTree n k
  | 0 => .leaf
  | k+1 => .node (fun _ ↦ d) (stay d k) (stay d k)

private theorem fiber_pos {n} (b : Fin (n+2)) :
    0<Fintype.card {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b} :=
  let σ:=RendezvousCoupling.force b (Fin.last (n+1)) (Equiv.refl _)
  Fintype.card_pos_iff.mpr ⟨⟨σ,RendezvousCoupling.force_at ..⟩⟩

private theorem prefix_size {m t : ℕ} (ht : t≤m) : (prefixSlots (m:=m) t).card=t := by
  apply card_bij' (fun i hi ↦ (⟨i.val,(mem_filter.1 hi).2⟩ : Fin t))
    (fun (i : Fin t) _ ↦ (i.castLE ht))
    (fun _ _ ↦ mem_univ _) (fun i _ ↦ mem_filter.2 ⟨mem_univ _,i.isLt⟩)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) |>.trans
  simp

private theorem nonhome_sum {n t} (b : Fin (n+2)) (ht : t≤n+1) :
    ∑ d∈univ.erase b,tourSurv (fun _ ↦ d) b t=(n+1:ℕ)-(t:ℝ) := by
  classical
  let V:=univ.erase b
  have vcard : V.card=n+1 := by simp [V]
  have per (σ : {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b}) :
      (∑ d∈V,if ∀ i∈prefixSlots t,d≠σ.val i then (1:ℝ) else 0)=(n+1:ℕ)-(t:ℝ) := by
    let C:=(prefixSlots t).image σ.val
    have sub : C⊆V := by
      intro d hd; obtain ⟨i,hi,rfl⟩ := mem_image.1 hd
      apply mem_erase.2 ⟨?_,mem_univ _⟩
      intro h; have he : i=Fin.last (n+1) := σ.val.injective (h.trans σ.property.symm)
      have hv := (mem_filter.1 hi).2; rw [he] at hv; simp at hv; omega
    have eq (d : Fin (n+2)) : (∀ i∈prefixSlots t,d≠σ.val i) ↔ d∉C := by simp [C,eq_comm]
    simp_rw [eq]; rw [sum_boole]
    have hh : V.filter (fun d ↦ d∉C)=V\C := by ext d; simp
    rw [hh,card_sdiff_of_subset sub,vcard]
    have cc : C.card=t := by rw [show C=(prefixSlots t).image σ.val from rfl,card_image_of_injective _ σ.val.injective,prefix_size (by omega)]
    rw [cc,Nat.cast_sub ht]
  unfold tourSurv; simp_rw [RendezvousStars.prob_as_sum,div_eq_mul_inv]
  rw [←sum_mul,sum_comm]
  simp_rw [show univ.erase b=V from rfl,per]
  simp only [sum_const,card_univ,nsmul_eq_mul]
  have hn : (Fintype.card {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b}:ℝ)≠0 := by exact_mod_cast (fiber_pos b).ne'
  field_simp

private theorem rank_sum (m : ℕ) :
    (∑ i : Fin m,((m:ℝ)-(i.val:ℝ)))=(m:ℝ)*((m:ℝ)+1)/2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc,Fin.val_last,Nat.cast_succ]
    have eq (i : Fin m) : (m:ℝ)+1-i.val=((m:ℝ)-i.val)+1 := by ring
    simp_rw [eq,sum_add_distrib,ih]; simp; ring

private theorem other_wait {m} {d b : Fin m} (h : d≠b) (t : ℕ) : waitSurv (fun _ ↦ d) b t=1 := by
  simp [waitSurv,Ne.symm h,h]

private theorem home_wait {n} (b : Fin (n+2)) : waitSurv (fun _ ↦ b) b (n+1)=0 := by
  have h : b∈(prefixSlots (m:=n+2) (n+1)).image (fun _ ↦ b) := by
    exact mem_image.2 ⟨0,mem_filter.2 ⟨mem_univ _,by simp⟩,rfl⟩
  simp [waitSurv,h]

private theorem other_tour {n} {d b : Fin (n+2)} (h : d≠b) : tourSurv (fun _ ↦ d) b (n+1)=0 := by
  have hh (σ : {σ : Equiv.Perm (Fin (n+2)) // σ (Fin.last (n+1))=b}) :
      ¬∀ i∈prefixSlots (n+1),d≠σ.val i := by
    intro no
    let i:=σ.val.symm d
    have hneq : i≠Fin.last (n+1) := fun hi ↦ h ((σ.val.apply_symm_apply d).symm.trans ((congrArg σ.val hi).trans σ.property))
    have hi : i.val<n+1 := Fin.lt_last_iff_ne_last.mpr hneq
    exact no i (mem_filter.2 ⟨mem_univ _,hi⟩) (σ.val.apply_symm_apply d).symm
  unfold tourSurv; rw [RendezvousStars.prob_as_sum]; simp [hh]

private theorem off_cost {n} (s : Parameters) (b : Fin (n+2)) :
    homeMean (univ.erase b) (fun d ↦ realCost s (fun _ ↦ d) b)≤s.p+s.q/2 := by
  let V:=univ.erase b
  let N:=n+2
  have hN : (0:ℝ)<(n+2:ℕ) := by positivity
  have hp : (0:ℝ)<(n+1:ℕ) := by positivity
  have cardV : V.card=n+1 := by simp [V]
  have av (i : Fin (n+1)) : homeMean V (fun d ↦ roundSurv s (fun _ ↦ d) b i.val)=
      s.p+s.q*(((n+1:ℕ)-(i.val:ℝ))/(n+1:ℕ)) := by
    unfold roundSurv; rw [mean_add,mean_smul,mean_smul]
    have w : homeMean V (fun d ↦ waitSurv (fun _ ↦ d) b i.val)=1 := by
      unfold homeMean
      rw [sum_congr rfl (fun d hd ↦ other_wait (mem_erase.1 hd).1 i.val),cardV]
      simp [cardV]; positivity
    have t := nonhome_sum b (show i.val≤n+1 by omega)
    simp only [w,mul_one]; unfold homeMean; rw [cardV,t]
  unfold realCost; rw [mean_sum]; simp_rw [mean_smul]
  change (∑ i : Fin (n+1),1/(n+2:ℕ)*homeMean V (fun d ↦ roundSurv s (fun _ ↦ d) b i.val))≤_
  simp_rw [av]; rw [←mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,←mul_sum]
  simp_rw [div_eq_mul_inv]; rw [←sum_mul,rank_sum]
  have hp' : ((n+1:ℕ):ℝ)≠0:=hp.ne'
  have hN' : ((n+2:ℕ):ℝ)≠0:=hN.ne'
  field_simp
  push_cast; nlinarith only [s.pos]

private theorem p_strict (s : Parameters) : 0<s.p := by
  by_contra! h; have hp : s.p=0 := le_antisymm h s.pos
  have hq : s.q=1 := by linarith only [s.pq,hp]
  have e:=s.wait; rw [hp,hq] at e; linarith only [e,s.low]

private theorem off_value {n} (s : Parameters) (b : Fin (n+2)) (k : ℕ) :
    homeMean (univ.erase b) (fun d ↦ (stay d k).value s b)≤s.c := by
  let V:=univ.erase b
  induction k with
  | zero => simp [stay,GameTree.value,homeMean]; linarith [s.low]
  | succ k ih =>
    have eqd (d : Fin (n+2)) (hd : d∈V) : (stay d (k+1)).value s b=
        realCost s (fun _ ↦ d) b+s.p*(stay d k).value s b := by
      have h := (mem_erase.1 hd).1
      simp [stay,GameTree.value,other_wait h,other_tour h]
    have av := mean_mono V (fun d hd ↦ (eqd d hd).le)
    rw [mean_add,mean_smul] at av
    linarith only [av,off_cost s b,mul_le_mul_of_nonneg_left ih s.pos,s.wait]

private theorem diag_value {n} (s : Parameters) (b : Fin (n+2)) (k : ℕ) :
    (stay b k).value s b≤1/s.p := by
  have hp := p_strict s
  induction k with
  | zero => simp [stay,GameTree.value,hp.le]
  | succ k ih =>
    dsimp [stay,GameTree.value]
    rw [home_wait]; simp only [zero_mul,mul_zero,add_zero]
    have vp := (game_value_range s b (stay b k)).1
    have m := mul_le_mul_of_nonneg_right (tour_unit (fun _ ↦ b) b (n+1)).2 vp
    have q := mul_le_mul_of_nonneg_left (m.trans (by simpa using ih)) s.qpos
    have hq : 1+s.q*(1/s.p)=1/s.p := by field_simp; linarith only [s.pq]
    simp only [one_div] at hq ⊢
    linarith only [q,(cost_unit s (fun _ ↦ b) b).2,hq]

/-- For any first-order optimal parameters, a fixed private home picked
uniformly once is an asymptotically optimal response. This estimate holds
simultaneously for every number of rounds. -/
theorem stationary_upper {n} (s : Parameters) (k : ℕ) :
    homeMean univ (fun d ↦ homeMean univ (fun b : Fin (n+2) ↦ (stay d k).value s b))≤
      s.c+1/(s.p*(n+2:ℕ)) := by
  have hN : (0:ℝ)<(n+2:ℕ) := by positivity
  have hp := p_strict s
  have hc : 0≤s.c := by linarith only [s.low]
  have point (b : Fin (n+2)) : homeMean univ (fun d ↦ (stay d k).value s b)≤s.c+1/(s.p*(n+2:ℕ)) := by
    have off:=off_value s b k; have diag:=diag_value s b k
    have card' : (univ.erase b).card=n+1 := by simp
    unfold homeMean at off ⊢
    rw [card',div_le_iff₀ (by positivity)] at off
    simp only [card_univ,Fintype.card_fin]; rw [div_le_iff₀ hN]
    have he := sum_erase_add (univ : Finset (Fin (n+2))) (fun d ↦ (stay d k).value s b) (mem_univ b)
    have eq : 1/(s.p*(n+2:ℕ))*(n+2:ℕ)=1/s.p := by field_simp
    push_cast at off he hN ⊢
    push_cast at eq
    nlinarith only [off,diag,he,eq,hc]
  have av := mean_mono univ (fun b _ ↦ point b)
  rw [mean_const _ (by simp)] at av
  convert av using 1
  unfold homeMean; simp only [div_eq_mul_inv,←sum_mul]
  rw [sum_comm]

end
end RendezvousReply
