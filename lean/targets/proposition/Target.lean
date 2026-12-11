import Mathlib

def wishpool_target_prop : Prop :=
  let frobeniusSum : ℕ → ℤ := fun m =>
    (Nat.rec (motive := fun _ => ℤ × ℤ) (2, -1)
      (fun _ pair => (pair.2, -pair.2 - 2 * pair.1)) m).1
  ∀ (m : ℕ), 5 ≤ m → Odd m →
    ∀ (K : Type) [Field K] [Fintype K] [CharP K 2],
      Fintype.card K = 2 ^ m →
      let absoluteTrace : K → K := fun w =>
        Finset.sum (Finset.range m) (fun i => w ^ (2 ^ i : ℕ))
      let parameterCount : ℕ :=
        Nat.card { w : K // w ≠ 0 ∧ absoluteTrace w = 0 ∧ absoluteTrace (w⁻¹) = 0 }
      4 * (parameterCount : ℤ) = (2 : ℤ) ^ m - 3 - frobeniusSum m
