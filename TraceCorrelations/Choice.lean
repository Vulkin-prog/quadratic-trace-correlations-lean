module

public import TraceCorrelations.Tickets

/-! # No infinite evaluation and no drift along the selected sign sequence -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem fee_children (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (s p : ℕ) :
    fee fast S h a s (p+1) + fee fast S h (other S p a) s (p+1) ≤
      2*fee fast S h a s p := by
  unfold fee
  split_ifs with u v
  · exact (bill_children fast S h a s p).le
  · rw [bill_children, ← show opening fast s = p by omega]
    exact mul_le_mul_of_nonneg_left (bill_bound fast S h ha s) (by norm_num)
  · omega
  · exact le_of_eq (by ring)

theorem cost_children (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (p : ℕ) :
    cost fast S h a (p+1) + cost fast S h (other S p a) (p+1) ≤
      2*(cost fast S h a p + reserve p) := by
  have eu : fee fast S h a p p = reserve p := by simp [fee,not_lt.mpr (opening_ge fast p)]
  unfold cost
  rw [← sum_add_distrib, ← eu, ← sum_range_succ,mul_sum]
  exact sum_le_sum fun s _ => fee_children fast S h ha s p

theorem table_succ (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (p : ℕ) :
    table fast S ξ h (p+1) = decideNext fast S h (table fast S ξ h p) p := rfl

theorem table_binary (fast : Bool) (S : Finset ℕ) {ξ : ℕ → ℝ} (hξ : Binary ξ)
    (h : ℕ → ℝ) (p : ℕ) : Binary (table fast S ξ h p) := by
  induction p with
  | zero => exact hξ
  | succ p ih =>
    rw [table_succ,decideNext]
    split
    · exact ih
    · exact other_binary _ _ ih

/-- Every finite decision is made with the same budget, including all
reservations already due. -/
theorem no_drift (fast : Bool) (S : Finset ℕ) {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ)
    (p : ℕ) : cost fast S h (table fast S ξ h p) p ≤ ∑ s ∈ range p, reserve s := by
  induction p with
  | zero => simp [cost]
  | succ p ih =>
    have he := cost_children fast S h (table_binary fast S hξ h p) p
    rw [table_succ,decideNext,sum_range_succ]
    split <;> linarith

theorem unchanged (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) {q p : ℕ}
    (hp : q ∈ S ∨ q ≠ p) :
    table fast S ξ h (p+1) q = table fast S ξ h p q := by
  rw [table_succ,decideNext]
  unfold other flipAt
  split_ifs <;> first | rfl | grind

theorem frozen (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) {q r : ℕ} (hqr : q < r) :
    table fast S ξ h r q = chosen fast S ξ h q := by
  change q+1 ≤ r at hqr
  induction r,hqr using Nat.le_induction with
  | base => rfl
  | succ p hp ih => exact (unchanged fast S ξ h (Or.inr (show q ≠ p by omega))).trans ih

theorem honored (fast : Bool) {S : Finset ℕ} (ξ h : ℕ → ℝ) {q : ℕ} (hq : q ∈ S) :
    chosen fast S ξ h q = ξ q := by
  have hc (p : ℕ) : table fast S ξ h p q = ξ q := by
    induction p with
    | zero => rfl
    | succ p ih => exact (unchanged fast S ξ h (Or.inl hq)).trans ih
  exact hc _

theorem chosen_binary (fast : Bool) (S : Finset ℕ) {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ) :
    Binary (chosen fast S ξ h) :=
  fun p => table_binary fast S hξ h (p+1) p

theorem factors (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Source (F fast S ξ h) ∧ Source (G fast S ξ h) ∧
    (∀ p ∈ S, Nat.Prime p → F fast S ξ h p = ξ p) ∧
    ∀ m, 0<m → F fast S ξ h m * G fast S ξ h m = h m := by
  have ha := sign_binary (chosen_binary fast S hξ h)
  have hf : Source (F fast S ξ h) := sign_source (chosen_binary fast S hξ h)
  refine ⟨hf,⟨?_,?_⟩,?_,?_⟩
  · intro m hm
    rw [← unit_iff,G,mul_mul_mul_comm,unit_sq (hh.1 _ hm),unit_sq (hf.1 _ hm),one_mul]
  · intro m n hm hn
    unfold G
    rw [hh.2 _ _ hm hn,hf.2 _ _ hm hn,mul_mul_mul_comm]
  · intro p hp hpr
    rw [F,sign_prime _ hpr,honored fast ξ h hp]
  · intro m hm
    rw [G,mul_left_comm,unit_sq (hf.1 m hm),mul_one]

end
end TraceCorrelations
end
