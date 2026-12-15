module

public import TraceCorrelations.Rankin
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Uniform quantitative costs at the logarithmic scale -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem count_levels {x T : ℕ} (hx : 0 < x) (h : x ≤ 4*T) (hl : 1 ≤ log T) :
    (Nat.log 2 x:ℝ) + 1 ≤ 10 * log T := by
  have hp : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have he : (2:ℝ)^(Nat.log 2 x) ≤ 4*T := by
    exact_mod_cast (Nat.pow_log_le_self _ hx.ne').trans h
  have hk := log_le_log (by positivity) he
  rw [log_pow, log_mul (by norm_num) hp.ne'] at hk
  nlinarith [Real.log_two_gt_d9, log_le_sub_one_of_pos (show (0:ℝ)<4 by norm_num),
    Nat.cast_nonneg (α:=ℝ) (Nat.log 2 x)]

/-- A moving pool of prescribed primes is allowed. -/
theorem mult_envelope {H T : ℕ} {S : Finset ℕ} {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    (hT : 2 ≤ T) (hH : H ≤ T) (hl : 1 ≤ log T)
    (ha : (#S:ℝ)+180*H*log T ≤ y*y^s) :
    (mult H T S:ℝ) ≤ (4:ℝ)^(2*s)*T^(2*s) * exp (2*y+1) * (10*log T) := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hz : (T:ℝ)+H+2 ≤ 4*T := by exact_mod_cast (show T+H+2 ≤ 4*T by omega)
  refine (mult_rankin H T S hs hy).trans ?_
  apply mul_le_mul _ (count_levels (by omega) (by omega) hl)
    (by positivity) (by have h0 : 0<log T := by linarith
                        positivity)
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · have hw : ((4*(T:ℝ))^2)^s = (4:ℝ)^(2*s)*T^(2*s) := by
      rw [← mul_rpow (by norm_num) ht.le, ← rpow_natCast_mul (by positivity)]
      norm_num
    exact (rpow_le_rpow (by positivity) (pow_le_pow_left₀ (by positivity) hz 2) hs).trans_eq hw
  · apply exp_le_exp.mpr
    have hh := count_levels (x:=T+H+2) (by omega) (by omega) hl
    have ht' : ((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s ≤ y := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) H)]
    linarith

theorem budget_eventual {c s g : ℝ} (hc : 0 < c) (hs : g < s) :
    ∀ᶠ L : ℝ in atTop, 181 * L^g * L ≤ (c*L)*(c*L)^s := by
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (sub_pos.mpr hs)).eventually (eventually_ge_atTop (181/(c*c^s)))]
    with L hL h
  have he := (div_le_iff₀ (by positivity : 0 < c*c^s)).mp h
  rw [mul_rpow hc.le hL.le, show s = g+(s-g) by ring, rpow_add hL]
  calc
    _ ≤ L^g * L * (L^(s-g)*(c*c^s)) := by
      rw [mul_assoc 181, mul_comm 181]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    _ = _ := by rw [show g+(s-g)=s by ring]; ring

theorem log_power_small {r : ℝ} (hr : 0 < r) (A : ℝ) :
    ∀ᶠ T : ℕ in atTop, A * log T ≤ (T:ℝ)^r := by
  have h := (isLittleO_log_rpow_atTop hr).bound
    (show (0:ℝ)< 1/(|A|+1) by positivity)
  filter_upwards [eventually_gt_atTop (1:ℕ), tendsto_natCast_atTop_atTop.eventually h]
    with T hT hu
  have ht : (1:ℝ) < T := by exact_mod_cast hT
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (log_pos ht),
    abs_of_pos (show 0 < (T:ℝ)^r from rpow_pos_of_pos (by linarith) _), one_div, inv_mul_eq_div] at hu
  have he := (le_div_iff₀ (by positivity)).mp hu
  exact (mul_le_mul_of_nonneg_right ((le_abs_self A).trans (le_add_of_nonneg_right zero_le_one))
    (log_pos ht).le).trans (by linarith)

theorem polylog_sublinear (g : ℝ) (hg : 0 ≤ g) :
    ∀ᶠ T : ℕ in atTop, (log T)^g ≤ (T:ℝ) := by
  filter_upwards [log_power_small (show 0<1/(g+1) by positivity) 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (1:ℝ))] with T h hh
  change 1 ≤ log T at hh
  rw [one_mul] at h
  calc
    _ ≤ (log T)^(g+1) := rpow_le_rpow_of_exponent_le hh (by linarith)
    _ ≤ ((T:ℝ)^(1/(g+1)))^(g+1) := rpow_le_rpow (by linarith) h (by linarith)
    _ = _ := by rw [← Real.rpow_mul (by positivity), one_div, inv_mul_cancel₀ (by linarith), rpow_one]

end
end TraceCorrelations
end
