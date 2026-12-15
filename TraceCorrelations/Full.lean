module

public import TraceCorrelations.Program
public import TraceCorrelations.Window

/-! # Finite expectations, uniform certificates and principal conclusions -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


/-- Exact evaluation of a uniform average over all free signs, starting
with an arbitrary prefix. It stabilizes at the displayed explicit cutoff. -/
theorem conditional_energy {H k p r : ℕ} (hr : (2^k+H+2)^2 < p+r)
    (S : Finset ℕ) (h a : ℕ → ℝ) :
    fair S h H k r p a = energy (fixed S p) h a H k := by
  induction r generalizing p a with
  | zero => exact (settled h S hr (fun _ _ => rfl)).symm
  | succ r ih =>
    change (fair S h H k r (p+1) a + fair S h H k r (p+1) (other S p a))/2 = _
    rw [ih (by omega),ih (by omega),energy_children]
    ring

/-- Lemma 7.1, with explicit finite expectation rather than an unspecified
probability model. The rational computation also gives the exact value. -/
theorem uniform_normalization {H k r : ℕ} (hr : (2^k+H+2)^2 < r)
    (S : Finset ℕ) (h : ℕ → ℚ) {a : ℕ → ℚ} (ha : Binary (liftQ a)) :
    fair S (liftQ h) H k r 0 (liftQ a) = (qEnergy S h a H k:ℝ) ∧
    fair S (liftQ h) H k r 0 (liftQ a) ≤ workFactor H k * mult H (2^k) S := by
  rw [conditional_energy (by omega),cast_energy,show fixed S 0=S by simp [fixed]]
  exact ⟨rfl,normalized S _ ha _ _⟩

theorem error_le_one (H : ℕ) {N : ℕ} (hN : 0<N) (f g h : ℕ → ℝ) :
    errorTV H N f g h ≤ 1 := by
  rw [errorTV,tv,div_le_iff₀ (by norm_num : (0:ℝ)<2)]
  have hp (V : Finset Label) : 0 ≤ empirical H N h V := by
    unfold empirical
    exact div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
  calc
    _ ≤ ∑ U ∈ cube H, ∑ V ∈ cube H,
        (joint H N f g U V + coupling H (empirical H N h) U V) := by
      refine sum_le_sum fun U _ => sum_le_sum fun V _ => ?_
      have hc : 0 ≤ coupling H (empirical H N h) U V := div_nonneg (hp _) (size_pos H).le
      have hj : 0 ≤ joint H N f g U V :=
        div_nonneg (sum_nonneg fun _ _ => by split <;> norm_num) (by positivity)
      exact abs_sub_le_iff.mpr ⟨by linarith,by linarith⟩
    _ = _ := by
      simp only [sum_add_distrib,joint_first,mass_one H hN]
      rw [sum_congr (s₁:=cube H) (s₂:=cube H) (g:=fun _ => (1:ℝ)/size H) rfl
        (fun _ hu => coupling_first (mass_one H hN h) hu)]
      simp [cube_count, nsmul_eq_mul,(size_pos H).ne']
      norm_num

/-- The slow calendar attains a sharper squared bound with the unchanged
prescription S. No pilot parameter or uncomputed tail is used. -/
theorem finite_uniform {H N : ℕ} (hH : 0<H) (hN : 0<N) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F false S ξ h) (G false S ξ h) h)^2 ≤
    min 1 (2^(9*H+2)*(Nat.clog 2 N+1:ℝ)^4*mult H (2^(Nat.clog 2 N)) S/(2:ℝ)^(Nat.clog 2 N)) := by
  have ht : 2^Nat.clog 2 N ≤ 2*N := by
    by_cases hn : N = 1
    · simp [hn]
    exact ceiling_limit (by omega)
  refine le_min ?_ (enclosing hH hN (Nat.le_pow_clog (by decide) N) ht false S hξ hh)
  simpa using pow_le_pow_left₀ (tv_nonneg _ _ _ _ _) (error_le_one H hN (F false S ξ h)
    (G false S ξ h) h) 2

/-- Theorem 1.3 with the moving-window hypothesis of Corollary 7.4,
for two explicit calendars. The threshold is common to all input sources. -/
theorem moving_selector (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : (fun N => (H N:ℝ)) =o[atTop] (fun N => log (log N)))
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by
  refine subpower_selector H hH (fun r hr => ?_) S he
  filter_upwards [hu.bound zero_lt_one,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      ((isLittleO_log_rpow_atTop hr).bound zero_lt_one),
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_gt_atTop 0)]
    with T h u k
  change 0 < log T at k
  rw [one_mul] at h
  have hw := h.trans u
  simpa only [Function.comp_apply, Real.norm_eq_abs, one_mul, abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (H T)),
    abs_of_nonneg (Real.rpow_pos_of_pos k r).le] using hw

end
end TraceCorrelations
end
