module

public import Weird470.OrderedFactors
public import Weird470.BrunMajor

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


def sample (X : ℕ) := Ioc 0 (X^2)
def total (X : ℕ) (F : ℕ → ℂ) := ∑ n ∈ sample X, F n
def progression (X : ℕ) (F : ℕ → ℂ) (q : ℕ) := ∑ n ∈ sample X with q ∣ n, F n
def loss (X : ℕ) (F : ℕ → ℂ) (q : ℕ) :=
  ‖progression X F q - total X F / q‖
def spread (X M : ℕ) (F : ℕ → ℂ) :=
  ∑ q ∈ Icc 1 M, (q.divisors.card:ℝ)*loss X F q
def against (X : ℕ) (F : ℕ → ℂ) :=
  (log (X:ℝ):ℂ) * ∑ n ∈ sample X with n.Prime, F n

def multilinear (z N k : ℕ) (F : ℕ → ℂ) :=
  ∑ v ∈ tapes z N (Fin k), F (∏ i, v i)

/-- Support and size of a normalized test function. -/
structure Envelope (X : ℕ) (C : ℝ) (F : ℕ → ℂ) (G : ℕ → ℝ) : Prop where
  cover : ∀ n, ‖F n‖ ≤ G n
  bounds : ∀ n, G n ≠ 0 → (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X
  size : ∀ n, G n ≤ C/(X:ℝ)^(0.65:ℝ)
  mass : (∑ n ∈ sample X, G n) ≤ C
  exact_count : ∀ q : ℕ, 1 ≤ q → |(∑ n ∈ sample X with q ∣ n, G n) -
    (∑ n ∈ sample X, G n)/(q:ℝ)| ≤ C/(X:ℝ)^(0.65:ℝ)

lemma Envelope.nonneg (h : Envelope X C F G) (n : ℕ) : 0 ≤ G n :=
  (norm_nonneg _).trans (h.cover n)

lemma Envelope.where (h : Envelope X C F G) {n : ℕ} (hn : F n ≠ 0) :
    (X:ℝ) ≤ C*n ∧ (n:ℝ) ≤ C*X :=
  h.bounds n ((norm_pos_iff.mpr hn).trans_le (h.cover n)).ne'

lemma Envelope.mem (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    {n : ℕ} (hn : F n ≠ 0) : n ∈ sample X := by
  obtain ⟨h₁,h₂⟩ := h.where hn
  rw [sample,mem_Ioc]
  constructor
  · by_contra! he
    rw [Nat.eq_zero_of_le_zero he,Nat.cast_zero,mul_zero] at h₁
    linarith
  · have hh := h₂.trans (mul_le_mul_of_nonneg_right hc (by positivity))
    rw [← sq] at hh
    exact_mod_cast hh

lemma Envelope.zero (h : Envelope X C F G) (hX : 1 < (X:ℝ)) (hc : C ≤ X)
    {n : ℕ} (hn : n ∉ sample X) : F n = 0 :=
  by_contra fun he => hn (h.mem hX hc he)

/-- Group an ordered factorization by its product. -/
lemma products_eq {ι : Type} [Fintype ι] [DecidableEq ι] {S : Finset (ι → ℕ)}
    (X : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    (∑ v ∈ S, F (∏ i, v i)) =
      ∑ n ∈ sample X, ((fiber S n).card:ℂ) * F n := by
  have he := sum_fiberwise_eq_sum_filter S (sample X) (fun v => ∏ i, v i)
    (fun v => F (∏ i, v i))
  rw [← sum_subset (filter_subset (fun v => (∏ i, v i) ∈ sample X) S)
    (fun v hv h => hf _ (fun he' => h (mem_filter.mpr ⟨hv,he'⟩))),← he]
  refine sum_congr rfl ?_
  intro n _
  have hx : ∀ v ∈ fiber S n, F (∏ i, v i) = F n :=
    fun v hv => congrArg F (mem_filter.mp hv).2
  rw [← nsmul_eq_mul,← sum_const]
  exact sum_congr rfl hx

lemma multi_eq (X z k : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    multilinear z (X^2) k F =
    ∑ n ∈ sample X, ((term z ^ k) n:ℂ) * F n := by
  rw [multilinear,products_eq X F hf]
  refine sum_congr rfl ?_
  intro n hn
  rw [formula_card z k (mem_Ioc.mp hn).2,Complex.ofReal_natCast]

lemma expanded (X z K : ℕ) (F : ℕ → ℂ) (hf : ∀ n, n ∉ sample X → F n = 0) :
    (∑ n ∈ sample X, (expansion z K n:ℂ) * F n) =
      ∑ j ∈ range K, (coeff j:ℂ) * multilinear z (X^2) (j+1) F := by
  simp_rw [expansion,Complex.ofReal_sum,Complex.ofReal_mul,sum_mul,
    multi_eq _ _ _ F hf,mul_sum,← mul_assoc]
  rw [sum_comm]

end Transfer
end Erdos470.Elementary
end
