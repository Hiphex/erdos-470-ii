import SlabLoss

/-!
# Integer geometry inside a lattice cell

If the cell begins at m and the row is m+t, the approximate product is
m*n + t*floor(X/m). The error estimates cover both possible supports.
-/

open Finset
noncomputable section
namespace PrimeReduction.Lattice

variable {X H M A B ℓ m n t a b : ℕ} {g : ℕ → ℝ} {F L : ℝ}

/-- The integer span of the support gives a strict real inequality. -/
theorem span_lt (hM : 1 ≤ M) (hB : 2*H/M ≤ B) :
    2*(H:ℝ) < ((B:ℝ)+1)*M := by
  exact_mod_cast (Nat.div_lt_iff_lt_mul hM).mp (show 2*H/M < B+1 by omega)

theorem start_below (hX : 2*H ≤ X) (hsep : H < X) (hm : M ≤ m)
    (hw : 2*ℓ ≤ M) (ht : t < ℓ) : t*(X/m) < X-H := by
  by_cases hz : X/m = 0
  · rw [hz,Nat.mul_zero]; omega
  have h : 2*t*(X/m) < m*(X/m) :=
    Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pos_of_ne_zero hz)
  rw [Nat.mul_assoc] at h
  have := Nat.mul_div_le X m
  omega

private lemma near_column (hM : 1 ≤ M) (hm : M ≤ m) (hB : 2*H/M ≤ B)
    (ht : t < ℓ) {c x : ℕ} (hc : m ≤ c) (hx : x ∈ Icc (X-H) (X+H))
    (he : (c:ℝ) * ((n:ℝ) - ↑(X/m)) = x - ((m:ℝ)+t) * ↑(X/m)) :
    |(n:ℝ) - ↑(X/m)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2 := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hc' : (m:ℝ) ≤ c := by exact_mod_cast hc
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  have hmp : 0 < (m:ℝ) := hM'.trans_le hm'
  have hy : |(x:ℝ)-X| ≤ H := by
    obtain ⟨h₁,h₂⟩ := mem_Icc.mp hx
    rw [abs_sub_le_iff]
    have h₃ : (X:ℝ) ≤ x+H := by exact_mod_cast (show X ≤ x+H by omega)
    have h₄ : (x:ℝ) ≤ X+H := by exact_mod_cast h₂
    constructor <;> linarith
  have hs : (H:ℝ) ≤ ((B:ℝ)+1)*m := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hm' (by positivity : 0 ≤ (B:ℝ)+1))
    linarith [span_lt hM hB, Nat.cast_nonneg (α := ℝ) H]
  have hrem : |(X:ℝ) - m * ↑(X/m:ℕ)| ≤ m := by
    have hlow : (m:ℝ)*↑(X/m:ℕ) ≤ X := by exact_mod_cast Nat.mul_div_le X m
    have hhi : (X:ℝ) ≤ ↑(X/m:ℕ)*m+(m:ℝ) :=
      by exact_mod_cast (Nat.lt_div_mul_add (a := X) (hM.trans hm)).le
    rw [abs_of_nonneg (sub_nonneg.mpr hlow)]
    linarith
  have hδ : (t:ℝ)*↑(X/m:ℕ) ≤ m*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    apply le_trans (mul_le_mul ht' (Nat.cast_div_le (m := X) (n := m))
      (by positivity) (by positivity))
    calc
      _ ≤ (ℓ:ℝ)*(X/M) := by gcongr
      _ = (M:ℝ)*(ℓ*X/(M:ℝ)^2) := by field_simp
      _ ≤ _ := by gcongr
  apply le_of_mul_le_mul_left _ hmp
  apply (mul_le_mul_of_nonneg_right hc' (abs_nonneg _)).trans
  rw [← abs_of_pos (hmp.trans_le hc'), ← abs_mul, he,
    show (x:ℝ)-((m:ℝ)+t)*↑(X/m:ℕ) =
      ((x:ℝ)-X) + (X - (m:ℝ)*↑(X/m:ℕ)) - t*↑(X/m:ℕ) by ring]
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)*↑(X/m:ℕ))]
  exact (add_le_add ((abs_add_le _ _).trans (add_le_add (hy.trans hs) hrem)) hδ).trans_eq
    (by ring)

private lemma corner_distance (h₀ : |(n:ℝ)-↑(X/m:ℕ)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2)
    (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |(↑((m+t+a)*(n+b)):ℝ) - ↑(m*n+t*(X/m)+a*(X/m)+b*m)| ≤ drift X M A B ℓ := by
  have hh : (t:ℝ)+a ≤ ℓ+(A:ℝ) := by exact_mod_cast (show t+a ≤ ℓ+A by omega)
  push_cast
  rw [show ((m:ℝ)+t+a)*(n+b)-(m*n+t*↑(X/m:ℕ)+a*↑(X/m:ℕ)+b*m) =
    ((t:ℝ)+a)*(n-↑(X/m:ℕ))+b*(t+a) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (t:ℝ)+a),
    abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*(t+a))]
  unfold drift
  exact add_le_add (mul_le_mul hh h₀ (abs_nonneg _) (by positivity))
    (mul_le_mul (Nat.cast_le.mpr hb) hh (by positivity) (by positivity))



theorem Window.product_eq (h : Window X H g F L) (m n : ℕ) :
    productWeight X H g m n = g (m*n) := by
  unfold productWeight
  split
  · rfl
  · exact (h.zero_of_out (by assumption)).symm

theorem Window.freeze_move (h : Window X H g F L)
    (hM : 1 ≤ M) (hm : M ≤ m) (hB : 2*H/M ≤ B) (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B)
    (hmem : (m+t)*n ∈ Icc (X-H) (X+H) ∨ m*n+t*(X/m) ∈ Icc (X-H) (X+H)) :
    |box (productWeight X H g) (m+t) (m+t+a) n (n+b) -
      four g (m*n+t*(X/m)) (a*(X/m)) (b*m)| ≤ variation F L * drift X M A B ℓ := by
  have h₀ : |(n:ℝ)-↑(X/m:ℕ)| ≤ 2+B+(ℓ:ℝ)*X/(M:ℝ)^2 := by
    rcases hmem with hx | hx
    · apply near_column hM hm hB ht (Nat.le_add_right m t) hx
      push_cast
      ring
    · apply near_column hM hm hB ht (le_refl m) hx
      push_cast
      ring
  simp only [box, h.product_eq, four]
  apply h.corner_move
  · simpa using corner_distance h₀ ht (Nat.zero_le A) (Nat.zero_le B)
  · simpa using corner_distance h₀ ht ha (Nat.zero_le B)
  · simpa using corner_distance h₀ ht (Nat.zero_le A) hb
  · exact corner_distance h₀ ht ha hb

private lemma shift_move (hM : 1 ≤ M) (hm : M ≤ m) (ht : t < ℓ)
    (ha : a ≤ A) (hb : b ≤ B) :
    |(↑(a*(X/m)):ℝ) - ↑(a*X/(m+t))| + |(↑(b*m):ℝ) - ↑(b*(m+t))| ≤ drift X M A B ℓ := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hmp := hM'.trans_le hm'
  have hmp' : 0 < (m:ℝ) + t := by positivity
  have hmt : 0 < m+t := by omega
  have ha' : (a:ℝ) ≤ A := by exact_mod_cast ha
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  let u := (↑(a*X/(m+t)):ℝ)
  let v := (a:ℝ)*↑(X/m:ℕ)
  have hv : v ≤ (a:ℝ)*X/m := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left Nat.cast_div_le (Nat.cast_nonneg _)
  have hu : (a:ℝ)*X/(m+t) ≤ u+1 := by
    simpa only [Nat.cast_add, Nat.cast_mul] using quotient_upper (a*X) hmt
  have hgap : (a:ℝ)*X/m - a*X/(m+t) ≤ A*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    rw [show (a:ℝ)*X/m - a*X/(m+t) = a*(t*X/(m*(m+t):ℝ)) by field_simp; ring, sq]
    gcongr
    linarith
  have hu' : u ≤ v + a := by
    calc
      _ ≤ (a:ℝ)*X/(m+t) := by
        simpa only [Nat.cast_add, Nat.cast_mul] using
          (Nat.cast_div_le (α := ℝ) (m := a*X) (n := m+t))
      _ ≤ a*(X/m:ℝ) := by rw [← mul_div_assoc]; gcongr; linarith
      _ ≤ a*(↑(X/m:ℕ)+(1:ℝ)) := mul_le_mul_of_nonneg_left
        (quotient_upper X (hM.trans hm)) (Nat.cast_nonneg _)
      _ = _ := by unfold v; ring
  have hd : |v-u| ≤ A+1+(A:ℝ)*((ℓ:ℝ)*X/(M:ℝ)^2) := by
    have hpos : 0 ≤ (A:ℝ)*((ℓ:ℝ)*X/(M:ℝ)^2) := by positivity
    exact abs_le.mpr ⟨by linarith,by linarith [Nat.cast_nonneg (α := ℝ) A]⟩
  rw [Nat.cast_mul, Nat.cast_mul b, Nat.cast_mul b, Nat.cast_add,
    show (b:ℝ)*m-b*(m+t) = -(b*t:ℝ) by ring, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (b:ℝ)*t)]
  apply (add_le_add hd (mul_le_mul (Nat.cast_le.mpr hb) ht' (by positivity) (by positivity))).trans
  have hℓ : (1:ℝ) ≤ ℓ := by exact_mod_cast (by omega : 1 ≤ ℓ)
  unfold drift
  have hpos : 0 ≤ (ℓ:ℝ)*X/(M:ℝ)^2 := by positivity
  nlinarith [Nat.cast_nonneg (α := ℝ) A, Nat.cast_nonneg (α := ℝ) B,
    Nat.cast_nonneg (α := ℝ) ℓ, mul_nonneg (Nat.cast_nonneg (α := ℝ) ℓ) hpos,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (Nat.cast_nonneg (α := ℝ) B)]



def actualRow (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  ∑ n ∈ Icc 1 (X+H), box (productWeight X H g) m (m+a) n (n+b)

def frozenRow (X H : ℕ) (g : ℕ → ℝ) (a b m t : ℕ) :=
  ∑ n ∈ Icc 1 (X+H), four g (m*n+t*(X/m)) (a*(X/m)) (b*m)

def cellMean (X H : ℕ) (g : ℕ → ℝ) (a b m : ℕ) :=
  (m:ℝ)⁻¹ * plainCorr X H g (a*(X/m)) (b*m)

theorem Window.thaw_error (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (ht : t < ℓ) (ha : a ≤ A) (hb : b ≤ B) :
    |cellMean X H g a b m - meanRow X H g a b (m+t)| ≤
      (2*(H:ℝ)+1) * (variation F L * drift X M A B ℓ / M + F^4 * ℓ / (M:ℝ)^2) := by
  have hM' : 0 < (M:ℝ) := by exact_mod_cast hM
  have hm' : (M:ℝ) ≤ m := by exact_mod_cast hm
  have hmp := hM'.trans_le hm'
  have ht' : (t:ℝ) ≤ ℓ := by exact_mod_cast ht.le
  have hweight : |(m:ℝ)⁻¹ - (↑(m+t:ℕ):ℝ)⁻¹| ≤ ℓ/(M:ℝ)^2 := by
    rw [Nat.cast_add, show (m:ℝ)⁻¹-(m+t:ℝ)⁻¹ = t/(m*(m+t):ℝ) by field_simp; ring,
      abs_of_nonneg (by positivity : 0 ≤ t/(m*(m+t):ℝ)), sq]
    gcongr
    linarith
  have hmove := h.corr_move (shift_move (X := X) hM hm ht ha hb)
  have hc := h.corr_bound (a*X/(m+t)) (b*(m+t))
  rw [cellMean,meanRow]
  apply (abs_sub_le _ ((m:ℝ)⁻¹ * plainCorr X H g (a*X/(m+t)) (b*(m+t))) _).trans
  rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hmp)]
  apply (add_le_add
    (mul_le_mul (inv_anti₀ hM' hm') hmove (abs_nonneg _) (by positivity))
    (mul_le_mul hweight hc (abs_nonneg _) (by positivity))).trans_eq
  ring

theorem Window.partial_error (h : Window X H g F L) (hM : 1 ≤ M) (hm : M ≤ m)
    (hB : 2*H/M ≤ B) (a b : ℕ) :
    |actualRow X H g a b m - meanRow X H g a b m| ≤
      ((B:ℝ)+1)*F^4 + (2*(H:ℝ)+1)*F^4/M := by
  apply (abs_sub _ _).trans
  apply add_le_add (shifted_row_le hM hB h.nonneg (fun i _ => h.size i) hm a b)
  rw [meanRow, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (m:ℝ)⁻¹)]
  rw [div_eq_inv_mul]
  exact mul_le_mul (inv_anti₀ (by exact_mod_cast hM) (Nat.cast_le.mpr hm))
    (h.corr_bound _ _) (abs_nonneg _) (by positivity)

#print axioms Window.freeze_move
#print axioms Window.thaw_error
#print axioms Window.partial_error

end PrimeReduction.Lattice
end
