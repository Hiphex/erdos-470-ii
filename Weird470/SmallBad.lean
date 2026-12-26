module

public import Weird470.SmallGroup
public import Weird470.SmallHarmonic

/-!
# The narrow factor

For a fixed factor r the remaining product lies in an interval of
length at most 8H/r. The upper sieve gives a logarithmic gain on this
interval. Summing over the exceptional coordinate costs O(e/δ).
-/

@[expose] public section

open Filter Real Finset
noncomputable section
namespace Erdos470.Elementary.Transfer
open DLog PrimeReduction.Lattice
open scoped Classical
namespace Small
variable {X H U A N K z k r : ℕ} {δ e E L : ℝ} {g : ℕ → ℝ}


lemma cover_interval (hH : 3*H < X) (hr : 0 < r) (hr' : r ≤ H) {n : ℕ}
    (hn : r*n ∈ Icc (X-3*H) (X+3*H)) :
    n ∈ Ioc ((X-3*H-1)/r) ((X-3*H-1)/r+(7*H/r+1)) := by
  obtain ⟨hl,hu⟩ := mem_Icc.mp hn
  rw [Nat.mul_comm r n] at hl hu
  refine mem_Ioc.mpr ⟨(Nat.div_lt_iff_lt_mul hr).mpr (by omega),?_⟩
  have hx := Nat.lt_div_mul_add (a:=X-3*H-1) hr
  have ht := Nat.lt_div_mul_add (a:=7*H) hr
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [Nat.add_mul,Nat.add_mul,one_mul]
  omega

lemma cover_length (hX : 2 ≤ X) (hδ : 0 < δ) (hr : 0 < r)
    (hs : (X:ℝ)^(4*δ)*r ≤ H) :
    r ≤ H ∧ (X:ℝ)^(4*δ) ≤ ((7*H/r+1:ℕ):ℝ) ∧
      ((7*H/r+1:ℕ):ℝ) ≤ 8*H/(r:ℝ) := by
  have hx : 1 < (X:ℝ) := by exact_mod_cast hX
  have hr' : r ≤ H := by
    have ht := (le_mul_of_one_le_left (Nat.cast_nonneg _)
      (one_le_rpow hx.le (by positivity))).trans hs
    exact_mod_cast ht
  refine ⟨hr',?_,?_⟩
  · apply le_of_mul_le_mul_right _ (Nat.cast_pos.mpr hr : (0:ℝ) < r)
    refine hs.trans ?_
    have ht := Nat.lt_div_mul_add (a:=7*H) hr
    have hn : H ≤ (7*H/r+1)*r := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast hn
  · rw [le_div_iff₀ (by positivity)]
    have ht := Nat.div_mul_le_self (7*H) r
    have hn : (7*H/r+1)*r ≤ 8*H := by rw [Nat.add_mul,one_mul]; omega
    exact_mod_cast hn

lemma factor_mass (hX : 2 ≤ X) (hδ : 0 < δ) (hk : k ≤ K)
    (hwin : Window X (3*H) g 192 L)
    (hmax : X+3*H < (⌊(X:ℝ)^δ⌋₊+1)^K) (hr : 0 < r)
    (hs : (X:ℝ)^(4*δ)*r ≤ H) (U : ℕ) :
    (∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ U (Fin k), |g (r*(∏ j, v j))|) ≤
      (multiplicity K:ℝ) * 6144 * H / (δ*log (X:ℝ)) / r := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let S := tapes z U (Fin k)
  let x := (X-3*H-1)/r
  let t := 7*H/r+1
  let D := (Ioc x (x+t)).filter (· ≤ X+3*H)
  obtain ⟨hr',ht,ht'⟩ := cover_length hX hδ hr hs
  have hsub (v) (_ : v ∈ S) (hg : |g (r*(∏ j, v j))| ≠ 0) : (∏ j, v j) ∈ D := by
    have hn := hwin.support _ (abs_ne_zero.mp hg)
    exact mem_filter.mpr ⟨cover_interval hwin.sep hr hr' hn,
      (Nat.le_mul_of_pos_left _ hr).trans (mem_Icc.mp hn).2⟩
  rw [group_one S (fun v => ∏ j, v j) D (fun n => |g (r*n)|) hsub]
  have hp := mult_pos K
  have hw := log_pos (by exact_mod_cast hX : 1 < (X:ℝ))
  calc
    _ ≤ (multiplicity K:ℝ)*192 * (∑ n ∈ D, rho z n) := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro n hn
      have hb := count_tapes (A:=S) (N:=U) (z:=z) (subset_refl _)
        (by simpa using hk) ((mem_filter.mp hn).2.trans_lt hmax)
      exact (mul_le_mul hb (hwin.size _) (abs_nonneg _)
        (mul_nonneg hp.le (rho_nonneg _ _))).trans_eq (by ring)
    _ ≤ (multiplicity K:ℝ)*192 * (4*t/(δ*log (X:ℝ))) :=
      mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg
        (filter_subset _ _) (fun _ _ _ => rho_nonneg _ _)).trans
        (rho_at_scale x hX hδ le_rfl ht)) (by positivity)
    _ ≤ (multiplicity K:ℝ)*192 * (4*(8*H/(r:ℝ))/(δ*log (X:ℝ))) := by
      unfold t
      gcongr
    _ = _ := by ring


/-- Numerical conditions used by the finite grouping argument. -/
structure Bounds (X H K U A N : ℕ) (δ e : ℝ) : Prop where
  x : 2 ≤ X
  h : 0 < H
  delta : 0 < δ
  width : 1 ≤ e*log (X:ℝ)
  upper : X+3*H < (⌊(X:ℝ)^δ⌋₊+1)^K
  uf : 1 ≤ U
  un : U ≤ N
  long : U*N < X-3*H
  short : A*U*U < X-3*H
  sieve : (X:ℝ)^(4*δ)*U ≤ H
  start : (X:ℝ)^(4*δ) ≤ A
  au : A ≤ U
  lo : (X:ℝ)^(1/3-6*e) ≤ A
  hi : (U:ℝ) ≤ (X:ℝ)^(1/3+2*e)

def bandCost (X H K : ℕ) (δ e : ℝ) :=
  (multiplicity K:ℝ)*6144*H/(δ*log (X:ℝ)) * (36*e/δ)

theorem Bounds.narrow_le (b : Bounds X H K U A N δ e) (i : Fin (k+1))
    (hk : k < K) (hwin : Window X (3*H) g 192 L) :
    |∑ v ∈ tapes ⌊(X:ℝ)^δ⌋₊ U (Fin (k+1)) with
        firstLarge U (lead v) i ∧ trail v i ≤ U, g (∏ j, v j)| ≤ bandCost X H K δ e := by
  let z := ⌊(X:ℝ)^δ⌋₊
  let D := (choices z U).filter fun r => A < r
  let c := (multiplicity K:ℝ)*6144*H/(δ*log (X:ℝ))
  have hx : 1 < (X:ℝ) := by exact_mod_cast b.x
  have hw := log_pos hx
  have hd := b.delta
  have hc : 0 ≤ c := by unfold c; positivity
  have hsub : D ⊆ Ioc A U := by
    intro r hr
    exact mem_Ioc.mpr ⟨(mem_filter.mp hr).2,(mem_choices.mp (mem_filter.mp hr).1).2.1⟩
  refine (narrow_cross z i b.uf (fun n hg => b.short.trans_le
    (mem_Icc.mp (hwin.support n hg)).1)).trans ?_
  calc
    _ ≤ c * ∑ r ∈ D, rho z r / r := by
      rw [mul_sum]
      refine sum_le_sum ?_
      intro r hr
      obtain ⟨hp,hu,hr'⟩ := mem_choices.mp (mem_filter.mp hr).1
      have hs := (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hu)
        (by positivity : 0 ≤ (X:ℝ)^(4*δ))).trans b.sieve
      rw [rho,ite_eq_left hr',← mul_div_assoc,mul_one]
      exact factor_mass b.x hd hk.le hwin b.upper (by omega) hs U
    _ ≤ _ := mul_le_mul_of_nonneg_left ((sum_le_sum_of_subset_of_nonneg hsub
      (fun _ _ _ => div_nonneg (rho_nonneg _ _) (by positivity))).trans
      (short_recip b.x hd b.start b.au b.lo b.hi b.width)) hc


end Small
end Erdos470.Elementary.Transfer
end
