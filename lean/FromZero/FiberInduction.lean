-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.FiberCompose
public import FromZero.Discount
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero.Match
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

variable {A : Type} [Fintype A] [DecidableEq A] {W : Weights A}
    {X B : Config A} {T : Finset A} {C K : ℝ}

lemma contracts_mono (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (h : Contracts W X B T C) (hk : C ≤ K) :
    Contracts W X B T K := by
  obtain ⟨F,hf,hk',h⟩ := h
  refine ⟨F,hf,hk',fun t π hπ => ?_⟩
  have hp := weight_nonneg W hw hs X t π
  obtain ⟨h₁,h₂⟩ := h t π hπ
  exact ⟨h₁.trans (mul_le_mul_of_nonneg_right hk hp),
    fun u hu z hz => (h₂ u hu z hz).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hk (penalty_nonneg hw _ _ _ _)) hp)⟩

/-- A uniform estimate for adding two opposite defects, for every anchor
in T at once. The remaining holes of B are allowed in the anchor set. -/
def SingleStep (W : Weights A) (B : Config A) (T : Finset A) (K : ℝ) :=
  ∀ a b : A, (false,a) ∈ B → (true,b) ∈ B →
    ∀ Y : Config A, (false,a) ∉ Y → (true,b) ∉ Y →
      Contracts W Y {(false,a),(true,b)} T K

theorem contracts_induction (hw : ∀ x y, 0 ≤ W.w x y) (hs : W.seed.bounded)
    (hk : 1 ≤ K) (hstep : SingleStep W B T K) (hd : Disjoint X B)
    (hb : (holes B).card = (doubles B).card) :
    Contracts W X B T ((2*K)^(holes B).card) := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hz : (holes B).card = 0
    · have hzero : B = ∅ := by
        apply Finset.card_eq_zero.mp
        have hsplit := (card_split B).1
        omega
      rw [hz,pow_zero,hzero]
      exact contracts_empty hw hs X T
    obtain ⟨a,ha⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hz)
    obtain ⟨b,hb'⟩ := Finset.card_pos.mp (show 0 < (doubles B).card by omega)
    have ha₁ : (false,a) ∈ B := (Finset.mem_filter.mp ha).2
    have hb₁ : (true,b) ∈ B := (Finset.mem_filter.mp hb').2
    let D : Config A := {(false,a),(true,b)}
    have hd₁ : D ⊆ B := by
      intro v hv
      simp only [D,Finset.mem_insert,Finset.mem_singleton] at hv
      rcases hv with rfl|rfl <;> assumption
    have hlt : B \ D ⊂ B := by
      refine ⟨Finset.sdiff_subset,fun h => ?_⟩
      exact (Finset.mem_sdiff.mp (h ha₁)).2 (by simp [D])
    have hh : holes (B \ D) = (holes B).erase a := by
      ext z
      simp [holes,D,and_comm]
    have he : doubles (B \ D) = (doubles B).erase b := by
      ext z
      simp [doubles,D,and_comm]
    have hcard : (holes (B \ D)).card = (doubles (B \ D)).card := by
      rw [hh,he,Finset.card_erase_of_mem ha,Finset.card_erase_of_mem hb',hb]
    have hdec : (holes B).card = (holes (B \ D)).card + 1 := by
      rw [hh,Finset.card_erase_of_mem ha]
      omega
    have hdis := hd.mono_right hlt.1
    have hrem : Disjoint (X ∪ (B \ D)) D :=
      Finset.disjoint_union_left.mpr ⟨hd.mono_right hd₁,Finset.sdiff_disjoint⟩
    have h₁ := ih _ hlt (fun x y hx hy => hstep x y (hlt.1 hx) (hlt.1 hy)) hdis hcard
    have h₂ := hstep a b ha₁ hb₁ (X ∪ (B \ D))
      (Finset.disjoint_right.mp hrem (by simp [D]))
      (Finset.disjoint_right.mp hrem (by simp [D]))
    have h₃ := contracts_union hw hs hdis hrem (by positivity) (by linarith) h₁ h₂
    rw [Finset.sdiff_union_of_subset hd₁] at h₃
    rw [hdec,pow_succ']
    exact h₃

end FromZero.Match
