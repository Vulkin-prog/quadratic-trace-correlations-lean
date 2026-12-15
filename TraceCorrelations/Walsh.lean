module

public import TraceCorrelations.Energy

/-! # Exact orthogonality on the labelled sign cube -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem cube_count (H : ℕ) : (#(cube H) : ℝ) = size H := by
  simp [cube,card_powerset,width,size]

theorem size_pos (H : ℕ) : 0 < size H := by unfold size; positivity

theorem walsh_symm (J U : Finset Label) : walsh J U = walsh U J := by
  simp only [walsh, coord, prod_ite,prod_const_one,mul_one,filter_mem_eq_inter,inter_comm]

theorem walsh_factor (U V : Finset Label) (i : Label) :
    (1:ℝ)+coord U i * coord V i = 2*(if i∈U ↔ i∈V then 1 else 0) := by
  by_cases hu : i ∈ U <;> by_cases hv : i ∈ V <;> norm_num [coord,hu,hv]

/-- The core orthogonality identity, retaining the empty character. -/
theorem orthogonal {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ cube H, walsh U J * walsh V J = if U=V then size H else 0 := by
  have e : (∀ i∈window H, i∈U ↔ i∈V) ↔ U=V := by
    constructor
    · intro a
      exact Finset.ext fun i => ⟨fun h => (a i (mem_powerset.mp hu h)).mp h,
        fun h => (a i (mem_powerset.mp hv h)).mpr h⟩
    · intro g; subst V; simp
  simp only [cube,walsh, ← prod_mul_distrib, ← prod_one_add]
  simp only [walsh_factor, prod_mul_distrib,prod_const,prod_boole,width,e,size]
  split <;> simp_all

theorem walsh_delta {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ probes H, walsh U J * walsh V J = (if U=V then size H else 0)-1 := by
  change ∑ J ∈ (cube H).erase ∅, _ = _
  rw [sum_erase_eq_sub (by simp [cube]),orthogonal hu hv]
  simp [walsh]

theorem walsh_bilinear {H : ℕ} (a : Finset Label → ℝ) {J K : Finset Label}
    (hJ : J ∈ probes H) (hK : K ∈ probes H) :
    (∑ U ∈ cube H, (walsh U J*a J)*(walsh U K*a K)) =
      if J=K then size H * a J^2 else 0 := by
  have h := orthogonal (H:=H) (U:=J) (V:=K) (mem_erase.mp hJ).2 (mem_erase.mp hK).2
  calc
    _ = (∑ U ∈ cube H, walsh J U*walsh K U) * (a J*a K) := by
      rw [sum_mul]
      exact sum_congr rfl fun U _ => by rw [walsh_symm J,walsh_symm K]; ring
    _ = _ := by rw [h]; split <;> simp_all [sq]

/-- Parseval on the nonconstant characters, in counting measure. -/
theorem parseval (H : ℕ) (a : Finset Label → ℝ) :
    (∑ U ∈ cube H, (∑ J ∈ probes H, walsh U J*a J)^2) =
    size H * ∑ J ∈ probes H, a J^2 := by
  simp only [sq,sum_mul_sum]
  rw [sum_comm,mul_sum]
  refine sum_congr rfl fun J hJ => ?_
  rw [sum_comm]
  calc
    _ = ∑ K ∈ probes H, if J=K then size H * a J^2 else 0 :=
      sum_congr rfl fun _ hK => walsh_bilinear a hJ hK
    _ = _ := by simp [hJ,sq]

theorem cs_cube (H : ℕ) (a : Finset Label → ℝ) :
    (∑ U ∈ cube H, |a U|)^2 ≤ size H * ∑ U ∈ cube H, a U^2 := by
  simpa [sq_abs,cube_count] using sum_mul_sq_le_sq_mul_sq (cube H)
    (fun _ => (1:ℝ)) (fun U => |a U|)

end
end TraceCorrelations
end
