module

public import TraceCorrelations.Discrepancy

/-! # A single finite bound for both schedules -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem paid_delay (fast : Bool) (S : Finset ℕ) (H k : ℕ) :
    toll fast S (batch H k) H k ≤
      2^(batch H k) * (mult H (2^k) (chargedSet fast S H k):ℝ) := by
  cases fast
  · exact le_rfl
  · exact le_mul_of_one_le_left (Nat.cast_nonneg (mult H (2^k) (fixed S (opening true (batch H k))))) (one_le_pow₀ (by norm_num))

theorem work_bound (H k : ℕ) : workFactor H k ≤ size H*(k+1)*2^k := by
  have h : (#(probes H):ℝ) ≤ size H := by
    rw [← cube_count]
    exact Nat.cast_le.mpr (card_le_card (erase_subset _ _))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- A bound retaining the exact batch number and its own multiplicity. -/
theorem exact_ticket {H N k s : ℕ} (hN : 0<N) (ht : N ≤ 2^k) (hs : fits s H k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (2*N*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      size H*((k+1:ℝ)*divisor fast S s H k) := by
  have e := discrepancy (H:=H) hN ht (chosen_binary fast S hξ h) hh
  exact e.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (realized hs fast S hξ h) (by positivity)) (size_pos H).le)

theorem divisor_bound (fast : Bool) (S : Finset ℕ) {H : ℕ} (hh : 0 < H) (k : ℕ) :
    size H*((k+1:ℝ)*divisor fast S (batch H k) H k) ≤
      4*(2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k)) := by
  let b := batch H k
  let M : ℝ := mult H (2^k) (chargedSet fast S H k)
  have hm : 0 ≤ M := by unfold M; positivity
  have hs := size_pos H
  have ht := toll_pos fast S b hh k
  have e : size H^2*2^H*2^(2*H) = 2^(9*H) := by
    rw [size,← pow_mul,← pow_add,← pow_add]
    congr 1
    omega
  unfold divisor
  calc
    _ ≤ size H*((k+1:ℝ)*((size H*(k+1)*2^k*(2^b*M))*(2^H*(4*8^b)))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (mul_le_mul (work_bound H k) (paid_delay fast S H k)
          ht.le (by positivity)) (by positivity)) (by positivity)) hs.le
    _ = 4*(size H^2*2^H*(k+1:ℝ)^2*2^k*M)*16^b := by
      rw [show (16:ℝ)=2*8 by norm_num,mul_pow]; ring
    _ ≤ 4*(size H^2*2^H*(k+1:ℝ)^2*2^k*M)*(2^(2*H)*(k+1:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (batch_square hh k) (by positivity)
    _ = _ := by rw [← e]; unfold M; ring

/-- Stronger form of Theorem 7.3 without a pilot. For the slow schedule the
set charged is precisely S. The formula holds at *all* prefixes N ≤ 2^k. -/
theorem finite_selector {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    ((N:ℝ)*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k) := by
  have e := (exact_ticket hN ht (batch_covers hH k) fast S hξ hh).trans
    (divisor_bound fast S hH k)
  linarith

theorem tv_nonneg (H N : ℕ) (f g h : ℕ → ℝ) : 0 ≤ errorTV H N f g h :=
  div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by norm_num)

/-- Squared error at the enclosing dyadic scale. In particular the exponent
of two can decrease from 10H+2 to 9H+2 with the original multiplicity. -/
theorem enclosing {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k) (hl : 2^k ≤ 2*N)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H+2)*(k+1:ℝ)^4*mult H (2^k) (chargedSet fast S H k)/(2:ℝ)^k := by
  have e := finite_selector hH hN ht fast S hξ hh
  let z := errorTV H N (F fast S ξ h) (G fast S ξ h) h
  have he : (2:ℝ)^k ≤ 2*N := by exact_mod_cast hl
  apply (le_div_iff₀ (by positivity)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ)<2^k)
  rw [pow_add]
  have hw := pow_le_pow_left₀ (by positivity) he 2
  linarith [mul_le_mul_of_nonneg_left hw (sq_nonneg z)]

end
end TraceCorrelations
end
