-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.MeasuredMarks
public import FromZero.MarkIntervals
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Patch
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys FixedU.BeforeCut
open scoped InnerProductSpace
variable {d : Dim} {L : ℕ} [NeZero L] {Z : Potential d L} {r : ℕ}
    {U C ε μ : ℝ} {F : Family d L} {x y : V d L} {A B : SetOfSites d L}
    {ψ : Vec d L} {f g : Ensemble d L}

open Labels Leaf ExactHubbard.Coherent WeakExchange.Flex WeakExchange.Absorb
variable {G : Layout d L} {t : G.Record} {u : Draw d G.q} {b c : ℝ}

variable {S : SpinTable d L}
    {hn : ‖ψ‖ = 1} {a : V d L}

lemma window_mean {ι : Type} [Fintype ι] (π : Law ι) (w : ι → ℝ) {N : ℝ} {m : Mark}
    (h : ∀ i, 0 < π.weight i → inWindow b N m (w i)) :
    inWindow b N m (π.mean w) := by
  have lo (c : ℝ) (f : ι → ℝ) (h : ∀ i, 0 < π.weight i → c ≤ f i) :
      c ≤ π.mean f := (π.mean_const c).symm.le.trans (π.mean_le h)
  have hi (c : ℝ) (f : ι → ℝ) (h : ∀ i, 0 < π.weight i → f i ≤ c) :
      π.mean f ≤ c := (π.mean_le h).trans_eq (π.mean_const c)
  cases m <;> simp only [inWindow] at h ⊢
  case full | thin =>
    exact ⟨lo _ _ fun i hp => (h i hp).1, hi _ _ fun i hp => (h i hp).2⟩
  case high => exact lo _ _ h
  case low =>
    rw [← Law.mean_scale]
    exact ⟨hi _ _ fun i hp => (h i hp).1, lo _ _ fun i hp => (h i hp).2⟩
  case negative =>
    rw [← Law.mean_scale]
    exact ⟨hi _ _ fun i hp => (h i hp).1, hi _ _ fun i hp => (h i hp).2⟩

theorem conditional_window (hu : 0 < U) (hb : b ∈ Set.Ioo (0:ℝ) (1/8))
    (hs : Supported G U b c t ψ) (ha : a ∈ G.centers 0)
    (h : Condition.Matches (original (d := d) ψ hn) (vacanciesAfter A) S.ν (spinPost S))
    (i : Fin S.n) :
    inWindow b (rhoStarConst d * G.scale U 0 ^ d.toNat) (G.tag t 0 a)
      (markMean G U a (Condition.liftLaw h i)) :=
  window_mean _ _ fun X hx => mark_window hu hb ha (fun hz => original_support h i hx (hs X hz))

theorem full_measured (hu : 0 < U) (hg : standard G U)
    (hb : b ∈ Set.Ioo (0:ℝ) (1/8)) (ht : t ∈ leaves G)
    {k : ℕ} (hk : k ≤ torusSites d L) (hψ : ψ ∈ sectorH d L k)
    (hs : Supported G U b c t ψ) (ha : a ∈ eligible G t)
    (h : Condition.Matches (original (d := d) ψ hn) (vacanciesAfter (voidSide G t u)) S.ν (spinPost S))
    (i : Fin S.n) (hi : 0 < S.ν.weight i) :
    1 - b ≤ cubeOcc (S.row i).raw G.grid (polaronR d U) a ∧
      cubeOcc (S.row i).raw G.grid (polaronR d U) a ≤
        2 + b + extraMean G U a (Condition.liftLaw h i) := by
  rw [eligible_eq] at ha
  obtain ⟨hf,hd⟩ := Finset.mem_inter.mp ha
  obtain ⟨hc,y,hy,hxy⟩ := Finset.mem_filter.mp hd
  have hr := near_read hu hg ht (Finset.mem_filter.mpr
    ⟨hc,y,hy,hxy.trans (Nat.mul_le_mul_right _ (by omega))⟩)
  have ha' : inReach G t a := ⟨hc,a,hc,fun h => (Finset.mem_sdiff.mp hf).2
    (void_nonfull h),by simp⟩
  have hw := conditional_window hu hb hs hc h i
  have hm : G.tag t 0 a = .full := by
    rcases (tag_legal G ht hr).2.2 with he|he
    · exact he
    exact ((Finset.mem_sdiff.mp hf).2 ((in_cells G fine _).mpr ⟨hc,by simpa using he⟩)).elim
  rw [hm,inWindow] at hw
  rw [conditional_split h ha' U i hi]
  exact ⟨hw.1.trans (le_add_of_nonneg_right (extra_nn hu h hk hψ a i)),
    add_le_add hw.2 le_rfl⟩

end FromZero.Patch
