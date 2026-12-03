module

public import PaddingCampaign
public import GroupedTourBoard
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section
namespace RendezvousLong
open Finset Rendezvous RendezvousCampaign RendezvousSparse

noncomputable section

abbrev Word (T : ℕ) := Fin T → Option (Fin 3)
abbrev Orders (T L : ℕ) := Fin T → Equiv.Perm (Fin L)
abbrev Moment (T L : ℕ) := Fin T × Fin L
abbrev Token (T L : ℕ) := Word T × Orders T L

def groupPoint {L : ℕ} (g : Fin 3) (i : Fin L) : Fin (3*L+1) :=
  (finProdFinEquiv (g,i)).succ

theorem groupPoint_inj {L : ℕ} {g h : Fin 3} {i k : Fin L} :
    groupPoint g i=groupPoint h k ↔ g=h ∧ i=k := by
  simp [groupPoint]

def visit {T L : ℕ} (a : Word T) (o : Orders T L) (s : Fin T) (i : Fin L) :
    Fin (3*L+1) :=
  match a s with
  | none => 0
  | some g => groupPoint g (o s i)

theorem visit_home {T L : ℕ} (a : Word T) (o : Orders T L) (s : Fin T) (i : Fin L) :
    visit a o s i=0 ↔ a s=none := by
  cases h : a s <;> simp [visit,h,groupPoint]

theorem tour_injective {T L : ℕ} (a : Word T) (o : Orders T L) (s : Fin T)
    (h : a s ≠ none) : Function.Injective (visit a o s) := by
  intro i k same
  cases ha : a s with
  | none => exact (h ha).elim
  | some g =>
    exact (o s).injective (groupPoint_inj.mp (by simpa [visit,ha] using same)).2

theorem tour_covers_group {T L : ℕ} (a : Word T) (o : Orders T L) (s : Fin T)
    (g : Fin 3) (h : a s=some g) :
    (univ : Finset (Fin L)).image (visit a o s) = univ.image (groupPoint g) := by
  ext y
  constructor
  · intro hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨o s i,mem_univ _,by simp [visit,h]⟩
  · intro hy
    obtain ⟨i,_,rfl⟩:=mem_image.mp hy
    exact mem_image.mpr ⟨(o s).symm i,mem_univ _,by simp [visit,h]⟩

def gameIndex (L : ℕ) := 3*L-1
def durationIndex (T L : ℕ) := T*L-2

theorem game_size {L : ℕ} (hL : 0<L) : gameIndex L+2=3*L+1 := by
  unfold gameIndex
  omega

theorem padded_board_size {L : ℕ} (hL : 0<L) (r : ℕ) :
    gameIndex L+r+2=3*L+1+r := by
  have base := game_size hL
  omega

theorem all_board_sizes {N : ℕ} (hN : 7≤N) :
    ∃ L r : ℕ, 2≤L ∧ r≤2 ∧ N=gameIndex L+r+2 := by
  let L := (N-1)/3
  let r := (N-1)%3
  have hL : 2≤L := by dsimp [L]; omega
  exact ⟨L,r,hL,by dsimp [r]; omega,by
    rw [padded_board_size (by omega : 0<L)]
    dsimp [L,r]
    omega⟩

theorem duration_size {T L : ℕ} (h : 2≤T*L) : durationIndex T L+2=T*L := by
  unfold durationIndex
  omega

def route {T L : ℕ} (hL : 0<L) (hT : 2≤T*L) (t : Token T L) :
    Prefix (gameIndex L) (durationIndex T L+2) :=
  fun i =>
    let si : Moment T L := finProdFinEquiv.symm (Fin.cast (duration_size hT) i)
    Fin.cast (game_size hL).symm (visit t.1 t.2 si.1 si.2)

def prefixCells (T L j k : ℕ) : Finset (Moment T L) :=
  univ.filter fun x ↦ x.1.val<j ∨ (x.1.val=j ∧ x.2.val<k)

def prefixBoard {T L : ℕ} (a b : Token T L) (j k : ℕ) : Finset (Edge (3*L+1)) :=
  (prefixCells T L j k).image fun x ↦
    (visit a.1 a.2 x.1 x.2,visit b.1 b.2 x.1 x.2)

theorem moment_before {T L j k : ℕ} (s : Fin T) (i : Fin L) (hk : k≤L) :
    (finProdFinEquiv (s,i)).val<j*L+k ↔ (s,i)∈prefixCells T L j k := by
  simp only [prefixCells,mem_filter,mem_univ,true_and]
  change i.val+L*s.val<j*L+k ↔ s.val<j ∨ s.val=j ∧ i.val<k
  rw [Nat.mul_comm L]
  have hi := i.isLt
  by_cases h : s.val<j
  · have e := Nat.mul_le_mul_right L (by omega : s.val+1≤j)
    rw [Nat.add_mul,one_mul] at e
    omega
  by_cases e : s.val=j
  · subst j
    omega
  have u := Nat.mul_le_mul_right L (by omega : j+1≤s.val)
  rw [Nat.add_mul,one_mul] at u
  omega

/-- The route visits survive exactly when the physical relative permutation avoids
the deduplicated board. No restrictions on repeated groups or the prefix length. -/
theorem campaignMiss_board {T L : ℕ} (hL : 0<L) (hT : 2≤T*L) (a b : Token T L)
    (j k : ℕ) (hk : k≤L) :
    campaignMiss (route hL hT a) (route hL hT b) (j*L+k) =
      prob (fun π : Equiv.Perm (Fin (3*L+1)) ↦ ∀e∈prefixBoard a b j k,e.1≠π e.2) := by
  let E := finCongr (game_size hL)
  let H := finCongr (duration_size hT)
  apply prob_congr E.permCongr
  intro π
  constructor
  · intro survive e he
    obtain ⟨⟨s,i⟩,hi,rfl⟩ := mem_image.mp he
    let t := H.symm (finProdFinEquiv (s,i))
    have ht : t.val<j*L+k := (moment_before s i hk).mpr hi
    have miss := survive t ht
    contrapose miss
    apply E.injective
    simpa [E,H,t,route,Equiv.permCongr_apply] using miss
  · intro survive t ht
    let si : Moment T L := finProdFinEquiv.symm (H t)
    have hsi : si∈prefixCells T L j k := by
      apply (moment_before si.1 si.2 hk).mp
      simpa [si,H,Nat.mod_add_div] using ht
    have miss := survive _ (mem_image_of_mem (fun x : Moment T L ↦
      (visit a.1 a.2 x.1 x.2,visit b.1 b.2 x.1 x.2)) hsi)
    contrapose miss
    simpa [E,H,si,route,Equiv.permCongr_apply] using congrArg E miss

/-- Side-label padding has the same additive cost for arbitrary finite word
distributions on the full private tokens, including their slot orders. -/
theorem padded_period {T L : ℕ} (hL : 0<L) (hT : 2≤T*L)
    (w : Token T L → ℝ) (hw : ∀a,0≤w a) (total : ∑ a,w a=1) (r h : ℕ) :
    periodMiss (fun a => extendedWord r (route hL hT a)) w h ≤
      periodMiss (route hL hT) w h + (r:ℝ)/((gameIndex L : ℝ)+2) :=
  extended_period (route hL hT) w hw total r h

theorem padded_value_upper {T L : ℕ} (hL : 0<L) (hT : 2≤T*L)
    (w : Token T L → ℝ) (hw : ∀a,0≤w a) (total : ∑ a,w a=1) (r : ℕ)
    (hs : periodMiss (fun a => extendedWord r (route hL hT a)) w
      (durationIndex T L+2)<1) :
    value (gameIndex L+r)/(gameIndex L+r+2:ℕ)≤ENNReal.ofReal
      (periodArea (fun a => extendedWord r (route hL hT a)) w /
        (1-periodMiss (fun a => extendedWord r (route hL hT a)) w (durationIndex T L+2))) :=
  periodic_value_upper _ _ hw total hs

end
end RendezvousLong
