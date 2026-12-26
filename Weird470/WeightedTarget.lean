module

public import Weird470.Elementary
public import Weird470.BilinearScale

/-!
# Interface for weighted Type II cancellation

T fixes a finite list of rational quadratic coefficients independently
of X. All linear frequencies in a fixed multiple of H/X are tested.
The normalizing factor log X belongs to each majorant, and the
dyadic cover costs one logarithm.
-/

@[expose] public section

open Finset
open PrimeReduction.Lattice
noncomputable section
namespace Erdos470.Elementary

def WeightedBilinear (X H U : ℕ) (g w : ℕ → ℝ) (E : ℝ) : Prop :=
  ∀ a b : ℕ → ℝ, (∀ m, |a m| ≤ w m) → (∀ n, |b n| ≤ w n) →
    |∑ m ∈ Icc (U+1) (X+H), ∑ n ∈ Icc (U+1) (X+H) with
       m*n ∈ Icc (X-H) (X+H), a m * b n * g (m*n)| ≤ E

def RationalWaves (X H T : ℕ) (g : ℕ → ℝ) : Prop :=
  ∀ q : ℕ, 1 ≤ q → q ≤ T → ∀ p : ℤ, p.natAbs ≤ T →
    ∀ β : ℝ, |β| ≤ T*(H:ℝ)/X →
      ‖quadWave X H g ((p:ℝ)/(2*q*X)) β‖ ≤ (H:ℝ)/T

structure BilinearRange (X H U R T : ℕ) : Prop where
  x : 3 ≤ X
  sep : 2*H ≤ X
  level : T ≤ R
  log : logScale X ≤ R
  lower : R^500 * X ≤ U * H
  upper : R^500 * H^3 ≤ X^2

def WeightedEstimate (C ε : ℝ) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ {X H U R : ℕ} {c g : ℕ → ℝ} {L : ℝ},
    BilinearRange X H U R T → Majorant R c C →
    Window X H g C L → L ≤ C*H/X → RationalWaves X H T g →
    WeightedBilinear X H U g (divisorSum R c) (ε*H*Real.log X)

def RoughEstimate (C ε : ℝ) : Prop :=
  ∃ T : ℕ, 1 ≤ T ∧ ∀ {X H U R z : ℕ} {c g : ℕ → ℝ} {L : ℝ},
    BilinearRange X H U R T → Majorant R c C →
    (∀ n, Real.log X * rho z n ≤ divisorSum R c n) →
    Window X H g C L → L ≤ C*H/X → RationalWaves X H T g →
    WeightedBilinear X H U g (rho z) (ε*H/Real.log X)



theorem WeightedBilinear.mono {X H U : ℕ} {g w : ℕ → ℝ} {E E' : ℝ}
    (h : WeightedBilinear X H U g w E) (he : E ≤ E') :
    WeightedBilinear X H U g w E' :=
  fun a b ha hb => (h a b ha hb).trans he

theorem WeightedEstimate.rough {C ε : ℝ} (h : WeightedEstimate C ε) : RoughEstimate C ε := by
  obtain ⟨T,hT,h⟩ := h
  refine ⟨T,hT,?_⟩
  intro X H U R z c g L hR hc hmajor hg hL hw a b ha hb
  have hx : 1 < (X:ℝ) := by exact_mod_cast (by have := hR.x; omega : 1 < X)
  have hp := Real.log_pos hx
  have hb' (f : ℕ → ℝ) (hf : ∀ n, |f n| ≤ rho z n) (n : ℕ) :
      |Real.log X * f n| ≤ divisorSum R c n := by
    rw [abs_mul, abs_of_pos hp]
    exact (mul_le_mul_of_nonneg_left (hf n) hp.le).trans (hmajor n)
  have he := h hR hc hg hL hw (fun m => Real.log X * a m) (fun n => Real.log X * b n)
    (hb' a ha) (hb' b hb)
  apply le_of_mul_le_mul_left _ (show 0 < Real.log X ^ 2 by positivity)
  rw [← abs_of_nonneg (sq_nonneg (Real.log X)), ← abs_mul]
  simp only [mul_sum]
  simp only [show ∀ m n : ℕ, Real.log X * a m * (Real.log X * b n) * g (m*n) =
    Real.log X ^ 2 * (a m * b n * g (m*n)) by intros; ring] at he
  exact he.trans_eq (by rw [abs_of_nonneg (sq_nonneg _)]; field_simp)


end Erdos470.Elementary
end
