module

public import TraceCorrelations.Branch

/-! # Two calendars of finite tests with a reserve paid at activation -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem opening_ge (fast : Bool) (s : ℕ) : s ≤ opening fast s := by
  have h : s < 4^s := Nat.lt_pow_self (by decide)
  unfold opening
  split <;> omega

theorem toll_pos (fast : Bool) (S : Finset ℕ) (s : ℕ) {H : ℕ} (hH : 0<H) (k : ℕ) :
    0 < toll fast S s H k := by
  have hw (U : Finset ℕ) : 0 < mult H (2^k) U := (mult_bounds U (by positivity) hH).1
  unfold toll
  split
  · exact_mod_cast hw _
  · exact mul_pos (by positivity) (by exact_mod_cast hw S)

theorem divisor_pos (fast : Bool) (S : Finset ℕ) (s : ℕ) {H : ℕ} (hH : 0<H) (k : ℕ) :
    0 < divisor fast S s H k :=
  mul_pos (mul_pos (work_pos hH k) (toll_pos fast S s hH k)) (by positivity)

theorem fee_pos (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s r : ℕ) :
    0 ≤ fee fast S h a s r := by
  unfold fee
  split
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => div_nonneg
      (energy_pos _ _ _ _ _) (divisor_pos _ _ _ (by omega) _).le
  · unfold reserve; positivity

theorem reserve_sum (n : ℕ) : (∑ s ∈ range n, reserve s) = 1-1/2^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,reserve,pow_succ]
    ring

theorem reserves (n : ℕ) : (∑ s ∈ range n, reserve s) ≤ 1 := by
  rw [reserve_sum]
  exact sub_le_self _ (by positivity)

theorem at_opening (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (s H k : ℕ) :
    energy (fixed S (opening fast s)) h a H k ≤ workFactor H k * toll fast S s H k := by
  cases fast
  · exact delayed S h ha s H k
  · exact normalized _ h ha H k

/-- No cylinder probability is needed in the fast schedule. The expected
new charge is bounded afresh under the full current assignment. -/
theorem bill_bound (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (s : ℕ) :
    bill fast S h a s (opening fast s) ≤ reserve s := by
  refine le_trans (b:=∑ i ∈ range (4^s), reserve i*reserve s)
    (sum_le_sum fun i _ => ?_) ?_
  · calc
      _ ≤ ∑ _ ∈ range (2*4^s), (1:ℝ)/(2^(i+1)*(4*8^s)) := by
        apply sum_le_sum
        intro k _
        apply (div_le_iff₀ (divisor_pos _ _ _ (by omega) _)).mpr
        refine (at_opening fast S h ha s (i+1) k).trans_eq ?_
        unfold divisor
        field_simp
      _ = _ := by
        rw [sum_const,nsmul_eq_mul,card_range,reserve,reserve]
        push_cast
        rw [show (4:ℝ)=2^2 by norm_num, show (8:ℝ)=2^3 by norm_num, ← pow_mul, ← pow_mul,
          pow_succ,pow_succ]
        field_simp
        ring
  · rw [← sum_mul]
    exact mul_le_of_le_one_left (by unfold reserve; positivity) (reserves _)

theorem other_binary (S : Finset ℕ) (p : ℕ) {a : ℕ → ℝ} (ha : Binary a) :
    Binary (other S p a) := by
  unfold other
  split
  · exact ha
  · exact flip_binary ha p

theorem energy_children (S : Finset ℕ) (h a : ℕ → ℝ) (p H k : ℕ) :
    energy (fixed S (p+1)) h a H k + energy (fixed S (p+1)) h (other S p a) H k =
      2*energy (fixed S p) h a H k := by
  rw [fixed_succ]
  unfold other
  split_ifs with hp
  · rw [insert_eq_of_mem (show p ∈ fixed S p from mem_union_left _ hp)]
    ring
  · exact branch (by simp [fixed,hp]) h a H k

theorem bill_children (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s p : ℕ) :
    bill fast S h a s (p+1) + bill fast S h (other S p a) s (p+1) =
      2*bill fast S h a s p := by
  simp only [bill, ← sum_add_distrib, ← add_div, energy_children,mul_sum,mul_div_assoc]

end
end TraceCorrelations
end
