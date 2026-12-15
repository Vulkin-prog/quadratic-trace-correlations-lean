module

public import TraceCorrelations.Blocks

/-! # A simultaneous prefix estimate at every length -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem top_charge (u : ℕ → ℝ) (k t : ℕ) :
    (∑ n ∈ Ico t (t+2^k), u n)^2 ≤ tree (tensor u) k t := by
  rw [← box_tensor]
  cases k with
  | zero => exact le_rfl
  | succ j =>
    rw [tree_succ]
    linarith [tree_tensor u j t,tree_tensor u j (t+2^j)]

theorem combine_charge {A B u v r : ℝ} (hr : 0 < r)
    (hu : u^2 ≤ A) (hv : v^2 ≤ r*B) : (u+v)^2 ≤ (r+1)*(A+B) := by
  apply le_of_mul_le_mul_left _ hr
  have a := mul_le_mul_of_nonneg_left hu (show 0 ≤ r*(r+1) by positivity)
  have b := mul_le_mul_of_nonneg_left hv (show 0 ≤ r+1 by positivity)
  linarith [sq_nonneg (r*u-v)]

theorem dyadic_prefix (u : ℕ → ℝ) {N k : ℕ} (h : N ≤ 2^k) (t : ℕ) :
    (∑ n ∈ Ico t (t+N), u n)^2 ≤ (k+1:ℝ)*tree (tensor u) k t := by
  induction k generalizing t N with
  | zero =>
    rw [pow_zero] at h
    interval_cases N
    · simpa using tree_tensor u 0 t
    · simpa using top_charge u 0 t
  | succ j ih =>
    rw [Nat.cast_succ]
    by_cases hh : N ≤ 2^j
    · refine (ih hh t).trans (mul_le_mul (by linarith) ?_ (tree_tensor u j t) (by positivity))
      rw [tree_succ,box_tensor]
      linarith [tree_tensor u j (t+2^j),sq_nonneg (∑ n ∈ Ico t (t+2^(j+1)), u n)]
    rw [pow_succ] at h
    have ee := ih (N:=N-2^j) (by omega) (t+2^j)
    rw [show t+2^j+(N-2^j)=t+N by omega] at ee
    rw [← sum_Ico_consecutive u (n:=t+2^j) (by omega) (by omega)]
    refine (combine_charge (by positivity) (top_charge u j t) ee).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [tree_succ,box_tensor]
    linarith [sq_nonneg (∑ n ∈ Ico t (t+2^(j+1)), u n)]

/-- Simultaneously control all partial sums within each given class. -/
theorem dyadic_classes {α : Type} {C : ℕ → α} {A : Finset α}
    (hC : ∀ n, C n ∈ A) (u : ℕ → ℝ) {k N : ℕ} (h : N ≤ 2^k) :
    (∑ a ∈ A, (∑ n ∈ range N, if C n = a then u n else 0)^2) ≤
      (k+1:ℝ)*tree (blocks C u) k 0 := by
  let G := fun (a : α) => tensor (fun i => if C i = a then u i else 0)
  have e : blocks C u = (fun n m => ∑ a ∈ A, G a n m) :=
    funext fun n => funext fun _ => blocks_expand u (hC n)
  rw [e,tree_sum,mul_sum]
  exact sum_le_sum fun a _ => by
    simpa [G,Nat.Ico_zero_eq_range] using dyadic_prefix
      (fun i => if C i = a then u i else 0) h 0

end
end TraceCorrelations
end
