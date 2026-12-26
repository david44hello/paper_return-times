-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import ReturnTimesLean.Defs.Uniformity
public import ReturnTimesLean.Defs.ChallengeDefs

/-!
# Helper lemmas for the real-object definitions

Re-exports all real-object definitions from `ChallengeDefs.lean` together with basic lemmas used
across the proof modules (`measurePreserving_intIter`, `orbitStep_of_nonneg`,
`orbitStep_eq_intIter`, `hostKraFactor_le`, `hostKraInfFactor_le`, `hostKraFactorGeneral_le`,
`uniformityPowerMod_one_eq`).
-/

@[expose] public section

namespace ReturnTimes

open MeasureTheory ProbabilityTheory Filter Topology

theorem measurePreserving_intIter {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : X ≃ᵐ X) (hT : MeasurePreserving T μ μ) (k : ℤ) :
    MeasurePreserving (intIter T k) μ μ := by
  have hTinv : MeasurePreserving T.symm μ μ := hT.symm T
  induction k using Int.induction_on with
  | zero =>
    have h0 : intIter T 0 = id := funext (intIter_zero T)
    rw [h0]; exact MeasurePreserving.id μ
  | succ n ih =>
    have h : intIter T (↑n + 1) = T ∘ intIter T ↑n := by
      funext x; rw [add_comm, intIter_add, intIter_one]; rfl
    rw [h]; exact hT.comp ih
  | pred n ih =>
    have h : intIter T (-(↑n : ℤ) - 1) = T.symm ∘ intIter T (-(↑n : ℤ)) := by
      funext x
      rw [show -(↑n : ℤ) - 1 = (-1) + (-(↑n : ℤ)) by ring, intIter_add]
      simp [intIter]
    rw [h]; exact hTinv.comp ih

theorem orbitStep_of_nonneg {X : Type*} [MeasurableSpace X] (T : X → X) {k : ℤ} (hk : 0 ≤ k)
    (x : X) : orbitStep T k x = T^[k.toNat] x := by
  classical
  simp [orbitStep, hk]

theorem orbitStep_eq_intIter {X : Type*} [MeasurableSpace X] (e : X ≃ᵐ X) (k : ℤ) (x : X) :
    orbitStep (e : X → X) k x = intIter e k x := by
  classical
  unfold orbitStep intIter
  by_cases hk : 0 ≤ k
  · simp only [hk, ↓reduceDIte]
    obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le hk
    simp [Equiv.Perm.coe_pow]
  · have hex : ∃ e' : X ≃ᵐ X, (e' : X → X) = (e : X → X) := ⟨e, rfl⟩
    simp only [hk, ↓reduceDIte, hex]
    have he : Classical.choose hex = e := by
      ext y; exact congrFun (Classical.choose_spec hex) y
    rw [he]
    have hneg : 0 ≤ -k := by omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le hneg
    have hk' : k = -(n : ℤ) := by omega
    rw [hk', neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast, ← inv_pow]
    change (⇑e.toEquiv.symm)^[n] x = ⇑((e.toEquiv⁻¹) ^ n) x
    rw [Equiv.Perm.coe_pow]
    rfl

theorem hostKraFactor_le {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (k : ℕ) :
    hostKraFactor μ T k ≤ mX := by
  cases k with
  | zero => exact invariants_le_ambient (T : X → X)
  | succ k => intro A hA; exact hA.1

theorem hostKraInfFactor_le {X : Type*} [mX : MeasurableSpace X] [StandardBorelSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) :
    hostKraInfFactor μ T ≤ mX :=
  iSup_le (hostKraFactor_le μ T)

theorem hostKraFactorGeneral_le {Y : Type*} [mY : MeasurableSpace Y]
    (ν : Measure Y) [IsProbabilityMeasure ν] (S : Y ≃ᵐ Y) (K : ℕ) :
    hostKraFactorGeneral ν S K ≤ mY := by
  refine iSup_le fun Z => iSup_le fun mZ => iSup_le fun _ => iSup_le fun R =>
    iSup_le fun π => iSup_le fun hπ => iSup_le fun _ => ?_
  have : IsProbabilityMeasure (ν.map π) := isProb_map hπ
  exact (MeasurableSpace.comap_mono (hostKraFactor_le (ν.map π) R K)).trans hπ.comap_le

theorem uniformityPowerMod_one_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (T : X ≃ᵐ X) (l : ℕ) (f : X → ℂ) :
    uniformityPowerMod μ T 1 l f = uniformityPower μ (intIter T) l f := by
  induction l generalizing f with
  | zero => rfl
  | succ l ih =>
    cases l with
    | zero => rfl
    | succ l' =>
      simp only [uniformityPowerMod, uniformityPower]
      congr 1
      funext H
      congr 1
      refine Finset.sum_congr rfl fun h _ => ih _

end ReturnTimes
