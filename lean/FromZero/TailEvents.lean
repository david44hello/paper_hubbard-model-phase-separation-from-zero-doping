-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.PadEvents
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
variable {d : Dim} {N q : ℕ}

private lemma pad_loss_enlargement_eq (d : Dim) {L M : ℕ}
    (hLM : L < M) (q : ℕ) :
    Pad.loss d M (M - L + q) =
      ((torusSites d M : ℝ) - (torusSites d L : ℝ)) + Pad.loss d L q := by
  have hsub : M - (M - L + q + 2) = L - (q + 2) := by
    omega
  simp only [Pad.loss, hsub]
  ring

theorem event_padding_limit (hn : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], ∀ [NeZero (Pad.nextSide N L)], q ≤ L →
      ∀ ψ : Vec d L, ‖ψ‖ = 1 → ∀ P : ℝ → Prop,
      |totalTest (d := d) (pureOp ψ) P q -
        totalTest (d := d) (pureOp (HPad.padVec (Pad.place d (Pad.side_lt hn L)) ψ)) P q| ≤
        δ * (torusSites d L:ℝ) := by
  have hlim :
      Tendsto
        (fun L : ℕ =>
          (torusSites d (Pad.nextSide N L) : ℝ) / (torusSites d L : ℝ) - 1 +
            Pad.loss d L q / (torusSites d L : ℝ))
        atTop (𝓝 (0 : ℝ)) := by
    have hconst :
        Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 (1 : ℝ)) :=
      tendsto_const_nhds
    simpa using
      ((Pad.volume_ratio d hn).sub hconst).add (Pad.loss_ratio d q)
  have hevent :
      ∀ᶠ L : ℕ in atTop,
        (torusSites d (Pad.nextSide N L) : ℝ) / (torusSites d L : ℝ) - 1 +
          Pad.loss d L q / (torusSites d L : ℝ) < δ :=
    hlim.eventually (Iio_mem_nhds hδ)
  filter_upwards [hevent] with L hbound
  intro instL instM hqL ψ hψ P
  have hv : (0 : ℝ) < (torusSites d L : ℝ) :=
    FixedU.torusSites_pos_real d
  have hratio_eq :
      Pad.loss d (Pad.nextSide N L) (Pad.nextSide N L - L + q) /
          (torusSites d L : ℝ) =
        (torusSites d (Pad.nextSide N L) : ℝ) / (torusSites d L : ℝ) - 1 +
          Pad.loss d L q / (torusSites d L : ℝ) := by
    rw [pad_loss_enlargement_eq d (Pad.side_lt hn L) q,
      add_div, sub_div, div_self (ne_of_gt hv)]
  have hloss :
      Pad.loss d (Pad.nextSide N L) (Pad.nextSide N L - L + q) ≤
        δ * (torusSites d L : ℝ) := by
    apply (div_le_iff₀ hv).mp
    rw [hratio_eq]
    exact le_of_lt hbound
  have hpad := abs_totalTest_sub_padVec_le_loss (d := d)
    (Pad.side_lt hn L) hqL ψ P
  simp only [hψ, one_pow, mul_one] at hpad
  exact hpad.trans hloss

end FromZero
