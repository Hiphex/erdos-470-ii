module

public import Weird470.TransferWeight

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary
namespace Transfer

open DLog

variable {X z K N R M k d q : ℕ} {C a b δ μ ν η : ℝ} {F : ℕ → ℂ} {G : ℕ → ℝ}


def before (z N M : ℕ) (i : Fin (k+1)) :=
  (tapes z N (Fin k)).filter (fun v => ∀ j : Fin k, i.succAbove j < i → v j ≤ M)
def firstLarge (M : ℕ) (v : Fin (k+1) → ℕ) (i : Fin (k+1)) : Prop :=
  M < v i ∧ ∀ j : Fin (k+1), j < i → v j ≤ M

open scoped Classical in
lemma mark_one (M : ℕ) (v : Fin (k+1) → ℕ) (c : ℂ) :
    (if ∀ i, v i ≤ M then c else 0) +
      (∑ i : Fin (k+1), if firstLarge M v i then c else 0) = c := by
  by_cases h : ∀ i, v i ≤ M
  · rw [ite_eq_left h]
    simp [firstLarge,not_lt_of_ge (h _)]
  rw [ite_eq_right h, zero_add]
  push Not at h
  let S := univ.filter fun i => M < v i
  have hs : S.Nonempty := by
    obtain ⟨u,hu⟩ := h
    exact ⟨u,mem_filter.mpr ⟨mem_univ u,hu⟩⟩
  let i := S.min' hs
  have hf : firstLarge M v i := by
    refine ⟨(mem_filter.mp (min'_mem S hs)).2,?_⟩
    intro j hj
    exact le_of_not_gt (fun he => hj.not_ge (min'_le _ _ (mem_filter.mpr ⟨mem_univ j,he⟩)))
  rw [sum_eq_single i _ (by simp),ite_eq_left hf]
  intro j _ hji
  apply ite_eq_right
  intro hj
  rcases lt_or_gt_of_ne hji with hl|hl
  · exact hj.1.not_ge (hf.2 j hl)
  · exact hf.1.not_ge (hj.2 i hl)

lemma mem_restriction {z N M k : ℕ} {v : Fin k → ℕ} (h : M ≤ N) :
    v ∈ tapes z M (Fin k) ↔ v ∈ tapes z N (Fin k) ∧ ∀ i, v i ≤ M := by
  simp only [mem_tapes,mem_choices]
  exact ⟨fun h' => ⟨fun i => ⟨(h' i).1,(h' i).2.1.trans h,(h' i).2.2⟩,
    fun i => (h' i).2.1⟩,fun h' i => ⟨(h'.1 i).1,h'.2 i,(h'.1 i).2.2⟩⟩

open scoped Classical in
lemma split_large (h : M ≤ N) (z k : ℕ) (F : ℕ → ℂ) :
    multilinear z N (k+1) F = multilinear z M (k+1) F +
      ∑ i : Fin (k+1), ∑ v ∈ tapes z N (Fin (k+1)) with firstLarge M v i, F (∏ j, v j) := by
  have ht : tapes z M (Fin (k+1)) =
      (tapes z N (Fin (k+1))).filter (fun v => ∀ i, v i ≤ M) := by
    ext v
    rw [mem_filter,mem_restriction h]
  unfold multilinear
  rw [ht]
  simp only [sum_filter]
  rw [sum_comm,← sum_add_distrib]
  refine sum_congr rfl ?_
  intro v _
  exact (mark_one M v _).symm

def select (z M r : ℕ) := if M < r then rho z r else 0

lemma select_sum {f : ℕ → ℂ} (hM : 1 ≤ M) (z X : ℕ) :
    (∑ r ∈ choices z (X^2) with M < r, f r) =
    ∑ r ∈ sample X, select z M r • f r := by
  classical
  have h : (choices z (X^2)).filter (M < ·) =
      (sample X).filter (fun r => M < r ∧ Rough z r) := by
    ext r
    simp only [mem_filter,mem_choices,sample,mem_Ioc]
    grind
  rw [h,sum_filter]
  apply sum_congr rfl
  intro r _
  unfold select rho
  split_ifs <;> simp_all

open scoped Classical in
lemma mark_reindex (z M N : ℕ) (i : Fin (k+1)) (F : ℕ → ℂ) :
    (∑ v ∈ tapes z N (Fin (k+1)) with firstLarge M v i, F (∏ j, v j)) =
      ∑ u ∈ before z N M i, ∑ r ∈ choices z N with M < r, F ((∏ j, u j)*r) := by
  rw [← sum_product' ]
  refine sum_bij' (fun v _ => ((fun j => v (i.succAbove j)),v i))
    (fun p _ => i.insertNth (α:=fun _ => ℕ) p.2 p.1) ?_ ?_ ?_ ?_ ?_
  · intro v hv
    obtain ⟨ht,hf⟩ := mem_filter.mp hv
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_tapes.mpr (fun j =>
      mem_tapes.mp ht (i.succAbove j)),fun j hj => hf.2 _ hj⟩,
      mem_filter.mpr ⟨mem_tapes.mp ht i,hf.1⟩⟩
  · rintro ⟨u,r⟩ hh
    obtain ⟨h₁,h₂⟩ := mem_product.mp hh
    obtain ⟨ht,hv⟩ := mem_filter.mp h₁
    obtain ⟨hr,hm⟩ := mem_filter.mp h₂
    refine mem_filter.mpr ⟨mem_tapes.mpr ?_,?_,?_⟩
    · intro j
      by_cases h : j = i
      · subst j
        simpa using hr
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq h
      simpa using mem_tapes.mp ht l
    · simpa using hm
    · intro j hj
      obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj.ne
      simpa using hv l hj
  · exact fun v _ => i.insertNth_self_removeNth v
  · rintro ⟨u,r⟩ _
    simp
  · intro v _
    rw [Fin.prod_univ_succAbove v i,mul_comm]

lemma marked (hM : 1 ≤ M) (h : M ≤ X^2) (z k : ℕ) (F : ℕ → ℂ) :
    multilinear z (X^2) (k+1) F - multilinear z M (k+1) F =
    ∑ i : Fin (k+1), ∑ u ∈ before z (X^2) M i,
      atFactor X (∏ j, u j) F (select z M) := by
  classical
  rw [split_large h,add_sub_cancel_left]
  refine sum_congr rfl ?_
  intro i _
  rw [mark_reindex]
  exact sum_congr rfl (fun u _ => select_sum (f:=fun r => F ((∏ j, u j)*r)) hM z X)

end Transfer
end Erdos470.Elementary
end
