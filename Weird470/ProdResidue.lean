module

public import Weird470.ProdPartition
public import Weird470.HTwist

/-!
# Rational additive twists

Record each factor modulo q and take one box sum per residue vector.
No coprimality assumption is needed.
-/

@[expose] public section

open Finset Real PrimeReduction.Cyclic
noncomputable section
namespace Erdos470.Elementary.Transfer

def idealTest (X : ℕ) (Y d e θ : ℝ) (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  w n * phase (θ * log (n:ℝ)) * (sharpTest Y d e (log ((n:ℝ)/X)) : ℂ) / n

def rationalTwist (p : ℤ) (q : ℕ) (n : ℕ) : ℂ := phase (((p:ℝ)/q) * n)

abbrev ResidueIndex (k q : ℕ) := Fin k → Fin q

def factorResidue {k q : ℕ} (r : ResidueIndex k q) (i : Fin k) (n : ℕ) : ℂ :=
  if n % q = (r i).val then 1 else 0

variable {X k q : ℕ} {δ : ℝ} {w : ℕ → ℂ}

theorem factorResidue_twist (r : ResidueIndex k q) (i : Fin k) :
    Twist q (factorResidue r i) := Twist.residue_indicator q _

private theorem rationalTwist_mod (p : ℤ) (hq : 0 < q) (n : ℕ) :
    rationalTwist p q n = rationalTwist p q (n%q) := by
  have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
  let m : ℕ := n/q
  have hn : (n:ℝ) = (↑(n%q):ℝ) + q * (m:ℝ) := by
    exact_mod_cast (Nat.mod_add_div n q).symm
  have hid : ((p:ℝ)/q)*n = ((p:ℝ)/q)*(↑(n%q):ℝ) + (↑(p * (m:ℤ):ℤ):ℝ) := by
    rw [hn]
    push_cast
    field_simp
  rw [rationalTwist, hid, phase_add, prod_phase_int, mul_one]
  rfl

theorem rationalTwist_twist (p : ℤ) (hq : 0 < q) : Twist q (rationalTwist p q) := by
  refine ⟨fun n => (norm_phase _).le, ?_⟩
  intro i j hij
  rw [rationalTwist_mod p hq i, rationalTwist_mod p hq j, hij]

private theorem prod_mod_induction (s : Finset (Fin k)) (v : Fin k → ℕ) :
    (∏ i ∈ s, v i % q) ≡ (∏ i ∈ s, v i) [MOD q] := by
  induction s using Finset.induction_on with
  | empty => exact Nat.ModEq.refl _
  | @insert i s hi ih =>
    rw [prod_insert hi, prod_insert hi]
    exact Nat.ModEq.mul (Nat.mod_mod _ _) ih

private theorem residue_expand (hq : 0 < q) (hw : Twist q w) (v : Fin k → ℕ) :
    w (∏ i, v i) = ∑ r : ResidueIndex k q, w (∏ i, (r i).val) *
      ∏ i, factorResidue r i (v i) := by
  let r₀ : ResidueIndex k q := fun i => ⟨v i % q, Nat.mod_lt _ hq⟩
  rw [sum_eq_single r₀]
  · have hid : ∀ i, factorResidue r₀ i (v i) = 1 := by
      intro i
      simp [factorResidue, r₀]
    simp only [hid, prod_const_one, mul_one]
    exact (hw.congr _ _ (prod_mod_induction _ v)).symm
  · intro r _ hr
    have h : ∃ i, v i % q ≠ (r i).val := by
      by_contra! h
      exact hr (funext fun i => Fin.ext (h i).symm)
    obtain ⟨i,hi⟩ := h
    rw [prod_eq_zero (f := fun l => factorResidue r l (v l)) (mem_univ i) (show factorResidue r i (v i) = 0 from ite_eq_right hi),
      mul_zero]
  · simp

private theorem boxWeight_mul (X : ℕ) (δ : ℝ) (v : Fin k → ℕ)
    (ξ : Fin k → ℕ → ℂ) :
    boxWeight X δ (fun _ _ => 1) v * (∏ i, ξ i (v i)) = boxWeight X δ ξ v := by
  simp [boxWeight, prod_mul_distrib]

/-- Exact box splitting, including the residue index for each coordinate. -/
theorem smallTuple_ideal_eq (hk : 0 < k) (hδ : 0 < δ) (hδ' : δ ≤ 0.001)
    (hX : 1 ≤ (X:ℝ)) (hq : 0 < q) (hw : Twist q w) (Y d e θ : ℝ) :
    smallTuple X δ k (idealTest X Y d e θ w) =
      ∑ r : BoxIndex k, ∑ z : ResidueIndex k q,
        w (∏ i, (z i).val) *
        boxSum X δ (lowerBox δ r) (upperBox δ r) (factorResidue z) θ (sharpTest Y d e) := by
  rw [smallTuple_full hX hδ, prodBox_partition hk hδ' hX, Finset.mul_sum]
  apply sum_congr rfl
  intro r _
  unfold boxSum
  simp_rw [Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  apply sum_congr rfl
  intro v _
  rw [idealTest, residue_expand hq hw]
  simp_rw [Finset.sum_mul, Finset.sum_div, Finset.mul_sum]
  apply sum_congr rfl
  intro z _
  rw [← boxWeight_mul X δ v (factorResidue z)]
  ring

end Erdos470.Elementary.Transfer
end
