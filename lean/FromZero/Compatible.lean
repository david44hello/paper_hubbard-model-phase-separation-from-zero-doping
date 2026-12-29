-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module

public import FromZero.TailEvents
public import FromZero.SpatialScale
import Mathlib

@[expose] public section
noncomputable section
namespace FromZero
open Filter Topology HubbardCoexistence HubbardFerro WeakExchange FixedU
open HubbardSurface ExactHubbard
open scoped Classical

open HubbardCoexistence.Phys
variable {d : Dim} {U ν ε ℓ η : ℝ} {q : ℕ}

/-- Bounds on an aligned torus. The lower bound has been multiplied
by the number of origins, so the charge term is unchanged by padding. -/
def Aligned (d : Dim) (U ν ε ℓ η : ℝ) (q : ℕ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ L : ℕ in atTop, ∀ [NeZero L], 4*q ∣ L →
    ∃ (Z : Potential d L) (Y : RotationAt d L) (C : ℝ) (k : ℕ),
    Realization (d := d) Y Z U C k ∧
    ∀ h ≤ torusSites d L, holeDensity d L h ≤ (1-ν)*critical d U →
    ∀ ψ ∈ sectorH d L h, ‖ψ‖ = 1 → |grandCost Z U h (Y ψ)| ≤ δ * volume d U L →
      let a := rhoStarConst d * ℓ ^ d.toNat
      totalTest (d := d) (pureOp ψ) (bad ν ε a) q ≤ η * torusSites d L ∧
      (h:ℝ)/(3 * critical d U) ≤ totalTest (d := d) (pureOp ψ) (rich ν a) q +
        η * torusSites d L

def AlignedLaw (d : Dim) : Prop :=
  ∀ ν : ℝ, 0 < ν → ν < 1 → ∃ U₀ : ℝ, 0 < U₀ ∧
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ t₀ : ℝ, 0 < t₀ ∧
    ∀ U ≥ U₀, ∀ t ≥ t₀, ∃ ℓ ∈ Set.Icc t (2*t), ∃ q : ℕ, 0 < q ∧
      ℓ * polaronR d U = q ∧ Aligned d U ν ε ℓ η q

lemma padded_density {L M h : ℕ} [NeZero L] [NeZero M] (hl : L < M) :
    holeDensity d M h ≤ holeDensity d L h :=
  div_le_div_of_nonneg_left (Nat.cast_nonneg h) (torusSites_pos_real d)
    (Nat.cast_le.mpr (Nat.pow_le_pow_left hl.le d.toNat))

lemma rich_units {L h : ℕ} [NeZero L] :
    (torusSites d L:ℝ) * (h / (3 * critical d U * (torusSites d L : ℝ)) - ε/2) =
      (h:ℝ) / (3 * critical d U) - ε/2 * torusSites d L := by
  rw [mul_sub,← div_div, mul_div_cancel₀ _ (torusSites_pos_real d).ne',mul_comm _ (ε/2)]

theorem origins_of_aligned (hden : DensityLaw d) (hal : AlignedLaw d) : OriginLaw d := by
  intro ν hn hn'
  obtain ⟨U₁,hU₁,hchoice⟩ := hal ν hn hn'
  obtain ⟨U₂,hpad⟩ := eventually_atTop.mp (padded_ground_in_band hden hn hn')
  refine ⟨max U₁ U₂,hU₁.trans_le (le_max_left _ _),?_⟩
  intro ε he
  have hw : 0 < priceWeight ε := div_pos he (by positivity)
  let η := min (priceWeight ε * ε/6) (ε/6)
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨t₀,h₀,hT⟩ := hchoice ε he η hη
  refine ⟨t₀,h₀,fun U hu t ht => ?_⟩
  obtain ⟨ℓ,hℓ,q,hq,heq,δ,hδ,hL⟩ := hT U ((le_max_left _ _).trans hu) t ht
  refine ⟨ℓ,hℓ,q,hq,heq,?_⟩
  let N := 4*q
  have hp : 0 < N := by unfold N; positivity
  have hv := (Pad.volume_ratio d hp).eventually
    (Iio_mem_nhds (show (1:ℝ) < 2 by norm_num))
  filter_upwards [(Pad.next_top hp).eventually hL,hv,
    hpad U ((le_max_right _ _).trans hu) N hp δ hδ,
    event_padding_limit (d := d) (q := q) hp hη] with L hA hratio hG hE
  intro inst hev hqL h hh hd ψ hg
  let M := Pad.nextSide N L
  have hLM : L < M := Pad.side_lt hp L
  have : NeZero M := ⟨by omega⟩
  obtain ⟨Z,Y,C,k,hy,hbound⟩ := hA (Pad.side_dvd N L)
  have hcost := hG hev h hh hd ψ hg Z Y C k hy
  have hM : h ≤ torusSites d M := hh.trans (Nat.pow_le_pow_left hLM.le _)
  have hsec := padVec_mem_sectorH (d := d) hLM hh hg.1
  have hnorm := (HPad.padVec_norm (Pad.place d hLM) ψ).trans hg.2.1
  obtain ⟨ha,hb⟩ := hbound h hM ((padded_density hLM).trans hd) _ hsec hnorm hcost
  let a := rhoStarConst d * ℓ ^ d.toNat
  have hb₁ := (abs_sub_le_iff.mp (hE hqL ψ hg.2.1 (bad ν ε a))).1
  have hb₂ := (abs_sub_le_iff.mp (hE hqL ψ hg.2.1 (rich ν a))).2
  have hN := torusSites_pos_real d (L := L)
  have hvol : (torusSites d M:ℝ) ≤ 2 * torusSites d L :=
    ((div_lt_iff₀ hN).mp hratio).le
  have hvol' := mul_le_mul_of_nonneg_left hvol hη.le
  have hcare : Fintype.card (V d L) = torusSites d L := card_site d.toNat L
  have hη₁ : η ≤ priceWeight ε * ε/6 := min_le_left _ _
  have hη₂ : η ≤ ε/6 := min_le_right _ _
  dsimp only
  rw [hcare,rich_units]
  unfold a at hb₁ hb₂
  change _ ≤ η * torusSites d M at ha
  change _ ≤ _ + η * torusSites d M at hb
  constructor
  · linarith only [ha,hb₁,hvol',mul_le_mul_of_nonneg_right hη₁ hN.le]
  · linarith only [hb,hb₂,hvol',mul_le_mul_of_nonneg_right hη₂ hN.le]

end FromZero
