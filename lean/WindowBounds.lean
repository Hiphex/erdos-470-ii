import BlockCost

/-!
# Elementary variation bounds for the four-point product
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H m n a b u v : ℕ} {F L D : ℝ} {g : ℕ → ℝ}

theorem logScale_ge (X : ℕ) : 1 ≤ logScale X :=
  le_add_of_nonneg_right (Real.log_nonneg (by have := Nat.cast_nonneg (α := ℝ) X; linarith))

theorem logScale_pos (X : ℕ) : 0 < logScale X := zero_lt_one.trans_le (logScale_ge X)

theorem sum_reciprocals {r : ℕ} (hr : r ≤ 2*X+2) :
    ∑ i ∈ Icc 1 r, (i:ℝ)⁻¹ ≤ logScale X := by
  by_cases h : r = 0
  · simpa [h] using (logScale_pos X).le
  have h' : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
  rw [logScale]
  apply le_trans _ (add_le_add (le_refl 1)
    (Real.log_le_log h' (by exact_mod_cast hr : (r:ℝ) ≤ 2*(X:ℝ)+2)))
  simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
    harmonic_le_one_add_log r

theorem abs_sum_card {ι : Type} {s : Finset ι} {f : ι → ℝ}
    (h : ∀ i ∈ s, |f i| ≤ D) : |∑ i ∈ s, f i| ≤ (s.card:ℝ)*D := by
  rw [← nsmul_eq_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ _ h)

theorem Window.Xpos (h : Window X H g F L) : 0 < X := (Nat.zero_le _).trans_lt h.sep

theorem Window.card (h : Window X H g F L) :
    ((Icc (X-H) (X+H)).card:ℝ) = 2*(H:ℝ)+1 := by
  have hX := h.sep
  rw [Nat.card_Icc, show X+H+1-(X-H) = 2*H+1 by omega]
  push_cast
  rfl

theorem Window.var_nonneg (h : Window X H g F L) : 0 ≤ variation F L := by
  have := h.nonneg
  have := h.diff_nonneg
  unfold variation
  positivity

private lemma Window.step_ordered (h : Window X H g F L) (hle : m ≤ n) :
    |g n - g m| ≤ L * ((n:ℝ)-m) := by
  have hw := abs_sum_card (s := Ico m n) (f := fun i => g (i+1) - g i) (fun i _ => h.step i)
  rw [sum_Ico_sub g hle, Nat.card_Ico, Nat.cast_sub hle, mul_comm] at hw
  exact hw

theorem Window.lipschitz (h : Window X H g F L) (m n : ℕ) :
    |g m - g n| ≤ L * |(m:ℝ)-n| := by
  rcases le_total n m with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (n:ℝ) ≤ m))]
    exact h.step_ordered hle
  · rw [abs_sub_comm, abs_sub_comm (m:ℝ),
      abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hle : (m:ℝ) ≤ n))]
    exact h.step_ordered hle

private lemma product_move {x y x' y' C W : ℝ} (hx : |x'| ≤ C) (hy : |y| ≤ C)
    (hxx : |x-x'| ≤ W) (hyy : |y-y'| ≤ W) :
    |x*y - x'*y'| ≤ 2*C*W := by
  have hC := (abs_nonneg _).trans hx
  have hW := (abs_nonneg _).trans hxx
  rw [show x*y-x'*y' = (x-x')*y+x'*(y-y') by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_mul]
  exact (add_le_add (mul_le_mul hxx hy (abs_nonneg _) hW)
    (mul_le_mul hx hyy (abs_nonneg _) hC)).trans_eq (by ring)

theorem Window.pair_bound (h : Window X H g F L) (i j : ℕ) : |g i * g j| ≤ F^2 := by
  rw [abs_mul, sq]
  exact mul_le_mul (h.size _) (h.size _) (abs_nonneg _) h.nonneg

theorem Window.four_bound (h : Window X H g F L) (x u v : ℕ) :
    |four g x u v| ≤ F^4 := by
  rw [four, abs_mul, show F^4 = F^2 * F^2 by ring]
  exact mul_le_mul (h.pair_bound _ _) (h.pair_bound _ _) (abs_nonneg _) (sq_nonneg _)



theorem Window.corner_move (h : Window X H g F L)
    {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : ℕ}
    (h₀ : |(a₀:ℝ)-b₀| ≤ D) (h₁ : |(a₁:ℝ)-b₁| ≤ D)
    (h₂ : |(a₂:ℝ)-b₂| ≤ D) (h₃ : |(a₃:ℝ)-b₃| ≤ D) :
    |g a₀ * g a₁ * (g a₂ * g a₃) - g b₀ * g b₁ * (g b₂ * g b₃)| ≤
      variation F L * D := by
  have hstep (i j : ℕ) (hi : |(i:ℝ)-j| ≤ D) : |g i - g j| ≤ L * D :=
    (h.lipschitz i j).trans (mul_le_mul_of_nonneg_left hi h.diff_nonneg)
  have hfirst := product_move (h.size b₀) (h.size a₁) (hstep _ _ h₀) (hstep _ _ h₁)
  have hsecond := product_move (h.size b₂) (h.size a₃) (hstep _ _ h₂) (hstep _ _ h₃)
  exact (product_move (h.pair_bound _ _) (h.pair_bound _ _) hfirst hsecond).trans_eq
    (by unfold variation; ring)

theorem Window.four_step (h : Window X H g F L) (x u v : ℕ) :
    |four g (x+1) u v - four g x u v| ≤ variation F L := by
  rw [← mul_one (variation F L)]
  apply h.corner_move <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

theorem Window.four_move (h : Window X H g F L) (x u v u' v' : ℕ) :
    |four g x u v - four g x u' v'| ≤
      variation F L * (|(u:ℝ)-u'| + |(v:ℝ)-v'|) := by
  apply h.corner_move
  · rw [sub_self, abs_zero]; positivity
  · simp only [Nat.cast_add, add_sub_add_left_eq_sub]
    exact le_add_of_nonneg_right (abs_nonneg _)
  · simp only [Nat.cast_add, add_sub_add_left_eq_sub]
    exact le_add_of_nonneg_left (abs_nonneg _)
  · push_cast
    rw [show (x:ℝ)+u+v-(x+u'+v') = ((u:ℝ)-u')+((v:ℝ)-v') by ring]
    exact abs_add_le _ _

theorem Window.corr_bound (h : Window X H g F L) (u v : ℕ) :
    |plainCorr X H g u v| ≤ (2*(H:ℝ)+1)*F^4 := by
  rw [← h.card]
  exact abs_sum_card (fun _ _ => h.four_bound _ _ _)

theorem Window.corr_move (h : Window X H g F L) {u' v' : ℕ}
    (hd : |(u:ℝ)-u'| + |(v:ℝ)-v'| ≤ D) :
    |plainCorr X H g u v - plainCorr X H g u' v'| ≤ (2*(H:ℝ)+1)*(variation F L * D) := by
  rw [plainCorr, plainCorr, ← sum_sub_distrib, ← h.card]
  exact abs_sum_card fun x _ => (h.four_move x _ _ _ _).trans
    (mul_le_mul_of_nonneg_left hd h.var_nonneg)

#print axioms Window.corner_move
#print axioms Window.four_step
#print axioms Window.corr_move

end PrimeReduction.Lattice
end
