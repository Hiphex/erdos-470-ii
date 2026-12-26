module

public import Weird470.ProdApprox

/-!
# Passing pointwise errors through ordered products

The number of representations of a product of k rough factors in the
relevant size range is bounded independently of X.
-/

@[expose] public section

open Finset Filter Real
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog

variable {k X H u v : ℕ} {δ e B T ε : ℝ}

private def smallTapes (X : ℕ) (δ : ℝ) (k : ℕ) :=
  tapes ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ (Fin k)

private theorem smallTapes_card (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X → ∀ n : ℕ,
      ((fiber (smallTapes X δ k) n).card : ℝ) ≤ M := by
  obtain ⟨C,hC⟩ := divisor_bound hδ (0.4 * k)
  refine ⟨(C:ℝ)^k, by positivity, ?_⟩
  intro X hX n
  by_cases h : (fiber (smallTapes X δ k) n).Nonempty
  · obtain ⟨v,hv⟩ := h
    obtain ⟨ht,hprod⟩ := mem_filter.mp hv
    subst n
    have hsize : ((∏ i, v i : ℕ):ℝ) ≤ (X:ℝ)^((0.4:ℝ)*k) := by
      rw [Nat.cast_prod,Real.rpow_mul_natCast (by positivity)]
      calc
        _ ≤ ∏ _ : Fin k, (X:ℝ)^(0.4:ℝ) := by
          apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
          intro i _
          exact (Nat.cast_le.mpr (mem_choices.mp (mem_tapes.mp ht i)).2.1).trans
            (Nat.floor_le (by positivity))
        _ = _ := by simp
    have h₁ := hC X hX _ hsize (tape_rough ht)
    have h₂ := fiber_bound (z:=⌊(X:ℝ)^δ⌋₊) (N:=⌊(X:ℝ)^(0.4:ℝ)⌋₊)
      (S:=smallTapes X δ k) (Subset.refl _) (∏ i, v i)
    rw [Fintype.card_fin] at h₂
    exact_mod_cast h₂.trans (Nat.pow_le_pow_left h₁ k)
  · rw [not_nonempty_iff_eq_empty.mp h, card_empty, Nat.cast_zero]
    positivity

theorem smallTuple_count (hδ : 0 < δ) (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X → ∀ (S : Finset ℕ) (F : ℕ → ℂ) (V : ℝ),
      0 ≤ V → (∀ n ∉ S, F n = 0) → (∀ n ∈ S, ‖F n‖ ≤ V) →
      ‖smallTuple X δ k F‖ ≤ log (X:ℝ) * M * (S.card * V) := by
  obtain ⟨M,hM,hC⟩ := smallTapes_card hδ k
  refine ⟨M,hM,?_⟩
  intro X hX S F V hV hF hV'
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hl := Real.log_nonneg hx
  let T := smallTapes X δ k
  let g (v : Fin k → ℕ) := ∏ i, v i
  have hid : multilinear ⌊(X:ℝ)^δ⌋₊ ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F =
      ∑ n ∈ S, ((fiber T n).card:ℂ) * F n := by
    have hsum := sum_fiberwise_eq_sum_filter T S g (fun v => F (g v))
    rw [sum_subset (filter_subset _ T)
      (fun v hv h => hF _ (fun hn => h (mem_filter.mpr ⟨hv,hn⟩)))] at hsum
    rw [← show (∑ v ∈ T, F (g v)) = multilinear ⌊(X:ℝ)^δ⌋₊
      ⌊(X:ℝ)^(0.4:ℝ)⌋₊ k F from rfl, ← hsum]
    apply sum_congr rfl
    intro n _
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hv => congrArg F (mem_filter.mp hv).2
  rw [smallTuple,hid,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hl,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hl
  have hpt n (hn : n ∈ S) : ‖((fiber T n).card:ℂ) * F n‖ ≤ M*V := by
    rw [norm_mul, Complex.norm_natCast]
    exact mul_le_mul (hC X hX n) (hV' n hn) (norm_nonneg _) hM
  exact (norm_sum_le_of_le S hpt).trans_eq (by rw [sum_const,nsmul_eq_mul]; ring)

theorem smallTuple_short_error (hδ : 0 < δ) (k : ℕ) (he : 0 < e)
    (hT : 0 ≤ T) (c : ℝ) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ∀ β : ℝ, ShortWindow X H u v e →
      |β| ≤ T*H/X →
      ‖smallTuple X δ k (short X H u v c β) - smallTuple X δ k (idealShort X H u v c β)‖ ≤ ε := by
  obtain ⟨M,hM,hcount⟩ := smallTuple_count hδ k
  have hs : ProdSlow (fun X => log (X:ℝ) * M * (8 * (phaseCost T c + 8))) :=
    (ProdSlow.logarithm.mul (ProdSlow.const _)).mul (ProdSlow.const _)
  filter_upwards [hs.neg_power_bound (show 0 < 3*e by positivity) hε] with X h
  intro H u v β hw hβ
  have hp := phaseCost_nonneg hT c
  have hh := hw.hpos
  have hl := Real.log_nonneg hw.xone
  have hid : smallTuple X δ k (short X H u v c β) - smallTuple X δ k (idealShort X H u v c β) =
      smallTuple X δ k (fun n => short X H u v c β n - idealShort X H u v c β n) := by
    simpa using (smallTuple_sub_mul X δ k (short X H u v c β) (idealShort X H u v c β) 1).symm
  rw [hid]
  apply (hcount X hw.xlarge (Ioc u v) _
    ((phaseCost T c + 8) * (X:ℝ)^(-(3*e)) / H) (by positivity)
    (fun n hn => hw.short_exact_outside hn c β) (fun n _ => hw.short_error hT hβ c n)).trans
  apply le_trans _ h
  exact (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hw.count (by positivity)) (by positivity)).trans_eq
      (by field_simp)

theorem smallTuple_broad_bound (hδ : 0 < δ) (k : ℕ) (B : ℝ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ X : ℕ, 2 ≤ X →
      ‖smallTuple X δ k (broad X B)‖ ≤ log (X:ℝ) * M := by
  obtain ⟨M,hM,hcount⟩ := smallTuple_count hδ k
  refine ⟨M * exp B, by positivity, ?_⟩
  intro X hX
  have hx : 1 ≤ (X:ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
  have hx₀ : 0 < (X:ℝ) := by linarith
  have hl := Real.log_nonneg hx
  let S := Ioc X ⌊exp B * (X:ℝ)⌋₊
  have h₁ n (hn : n ∈ S) : ‖broad X B n‖ ≤ 1 / (X:ℝ) := by
    rw [broad,ite_eq_left hn,norm_div,norm_one,Complex.norm_natCast]
    exact div_le_div_of_nonneg_left zero_le_one hx₀ (Nat.cast_le.mpr (mem_Ioc.mp hn).1.le)
  have h₂ : (S.card:ℝ) ≤ exp B * (X:ℝ) := by
    unfold S
    rw [Nat.card_Ioc]
    exact (Nat.cast_le.mpr (Nat.sub_le _ _)).trans (Nat.floor_le (by positivity))
  apply (hcount X hX S _ _ (by positivity : 0 ≤ 1/(X:ℝ))
    (fun n hn => ite_eq_right hn) h₁).trans
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity))
    (by positivity)).trans_eq (by field_simp)

theorem smallTuple_broad_error (hδ : 0 < δ) (k : ℕ) (he : 0 < e)
    (hB : 1 ≤ B) (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ H u v : ℕ, ShortWindow X H u v e →
      ‖((((v:ℝ)-u)/(H*B):ℝ):ℂ) * smallTuple X δ k (broad X B) -
        (((logEnd X H v-logEnd X H u)/B:ℝ):ℂ) * smallTuple X δ k (broad X B)‖ ≤ ε := by
  obtain ⟨M,hM,hbound⟩ := smallTuple_broad_bound hδ k B
  have hs : ProdSlow (fun X => 64 * (log (X:ℝ)*M)) :=
    (ProdSlow.const _).mul (ProdSlow.logarithm.mul (ProdSlow.const _))
  filter_upwards [hs.neg_power_bound (show 0 < 3*e by positivity) hε] with X h
  intro H u v hw
  have hc : |((v:ℝ)-u)/(H*B) - (logEnd X H v-logEnd X H u)/B| ≤ 64 * (X:ℝ)^(-(3*e)) := by
    rw [show ((v:ℝ)-u)/(H*B) = ((v:ℝ)-u)/H/B by ring, ← sub_div, abs_div, abs_of_pos (by linarith : 0 < B)]
    apply (div_le_self (abs_nonneg _) hB).trans
    apply hw.logEnd_width.trans
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hw.tiny (by norm_num)
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul hc (hbound X hw.xlarge) (norm_nonneg _) (by positivity)).trans
    (le_trans (by ring_nf; exact le_rfl) h)

end Erdos470.Elementary.Transfer
end
