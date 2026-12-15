module

public import TraceCorrelations.Uniform
public import TraceCorrelations.Oracle

/-! # Normality, continuity and the transfer of limits in either direction -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem mass_one (H : ℕ) {N : ℕ} (hN : 0<N) (h : ℕ → ℝ) :
    (∑ U ∈ cube H, empirical H N h U) = 1 := by
  simp only [empirical,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  have hw (n : ℕ) : word H h n ∈ cube H := word_ok _ _ _
  simp [hw, Nat.ne_of_gt hN]

theorem joint_first (H N : ℕ) (f g : ℕ → ℝ) (U : Finset Label) :
    (∑ V ∈ cube H, joint H N f g U V) = empirical H N f U := by
  simp only [joint,empirical,div_eq_mul_inv,← sum_mul]
  rw [sum_comm]
  refine congrArg (· * (N:ℝ)⁻¹) (sum_congr rfl fun n _ => ?_)
  have h : word H g n ∈ cube H := word_ok _ _ _
  by_cases e : word H f n = U <;> simp [e,h]

theorem joint_second (H N : ℕ) (f g : ℕ → ℝ) (V : Finset Label) :
    (∑ U ∈ cube H, joint H N f g U V) = empirical H N g V := by
  simpa only [joint,and_comm] using joint_first H N g f V

theorem coupling_first {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν U V) = 1 / size H := by
  simp only [coupling,div_eq_mul_inv,← sum_mul,xor_sum hu ν,hν]

theorem coupling_second {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν V U) = 1 / size H := by
  simpa only [coupling,xor_comm U] using coupling_first hν hu

theorem tends_zero {H : ℕ} (hH : 0<H) (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Tendsto (fun N => errorTV H N (F fast S ξ h) (G fast S ξ h) h) atTop (𝓝 0) := by
  have he := (tendsto_rpow_neg_atTop (show (0:ℝ)<1/4 by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he
    (Eventually.of_forall fun N => tv_nonneg _ _ _ _ _) ?_
  filter_upwards [fixed_selector hH S (show (0:ℝ)<1/4 by norm_num)] with N hn
  have hu := hn fast ξ h hξ hh
  rw [show (-1/2+1/4:ℝ) = -(1/4) by norm_num] at hu
  exact hu

theorem atom_limit {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    Tendsto (fun N => joint H N f g U V - coupling H (empirical H N h) U V) atTop (𝓝 0) := by
  have h2 := he.mul_const 2
  rw [zero_mul] at h2
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h2
    (fun _ => norm_nonneg _) ?_
  intro N
  simp only [Real.norm_eq_abs,errorTV,tv,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  let z := fun X Y => |joint H N f g X Y - coupling H (empirical H N h) X Y|
  exact le_trans (single_le_sum (f:=z U) (fun _ _ => abs_nonneg _) hv)
    (single_le_sum (f:=fun X => ∑ Y ∈ cube H, z X Y)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hu)

/-- Normality of both factors needs no limit law for the input. -/
theorem both_normal (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Normal (F fast S ξ h) ∧ Normal (G fast S ξ h) := by
  constructor
  · intro H hH U hu
    have e := tends_zero hH fast S hξ hh
    have eh := tendsto_finsetSum (cube H) (fun V hv => atom_limit e hu hv)
    simp only [sum_const_zero] at eh
    apply tendsto_sub_nhds_zero_iff.mp
    exact eh.congr' (by
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [sum_sub_distrib,joint_first,coupling_first (mass_one H hn h) hu])
  · intro H hH V hv
    have e := tends_zero hH fast S hξ hh
    have eh := tendsto_finsetSum (cube H) (fun U hu => atom_limit e hu hv)
    simp only [sum_const_zero] at eh
    apply tendsto_sub_nhds_zero_iff.mp
    exact eh.congr' (by
      filter_upwards [eventually_gt_atTop 0] with N hn
      rw [sum_sub_distrib,joint_second,coupling_second (mass_one H hn h) hv])

end
end TraceCorrelations
end
