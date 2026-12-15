module

public import TraceCorrelations.Collision

/-! # Collisions in the full three-trace window -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section


theorem root_shift {q H : ℕ} {x : ℤ} (hq : 17<q) {i j : Label}
    (hi : i ∈ zeros q H x) (hj : j ∈ zeros q H x) (h : i ≠ j) : i.1 ≠ j.1 := by
  intro h0
  obtain ⟨u,a⟩ := mem_filter.mp hi
  obtain ⟨v,b⟩ := mem_filter.mp hj
  rw [h0] at a
  have hw : (q:ℤ) ∣ i.2-j.2 := by simpa only [sub_sub_sub_cancel_left] using dvd_sub b a
  obtain ⟨c,d,_⟩ := d_bounds (win.mp u).2
  obtain ⟨e,f,_⟩ := d_bounds (win.mp v).2
  have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hw (by omega)
  exact h (Prod.ext h0 (sub_eq_zero.mp hz))

theorem sorted_three {q H : ℕ} {x : ℤ} (hp : q.Prime) (hq : 17<q)
    (hH : (H-1)^3+16*(H-1) < 4*q) {i j l : Label}
    (hi : i ∈ zeros q H x) (hj : j ∈ zeros q H x) (hl : l ∈ zeros q H x)
    (hij : i.1 < j.1) (hjl : j.1 < l.1) : False := by
  obtain ⟨u,a⟩ := mem_filter.mp hi
  obtain ⟨v,b⟩ := mem_filter.mp hj
  obtain ⟨w,c⟩ := mem_filter.mp hl
  let A := (j.1:ℤ)-i.1
  let B := (l.1:ℤ)-j.1
  have hB : 0<B := by unfold B; omega
  have hA : 0<A := by unfold A; omega
  have hr := triple_span hp hq hA hB (win.mp u).2 (win.mp v).2 (win.mp w).2 a
    (by rw [show x+i.1+A=x+j.1 by unfold A; ring]; exact b)
    (by rw [show x+i.1+A+B=x+l.1 by unfold A B; ring]; exact c)
  have hw := (win.mp w).1
  have hs : A+B ≤ ((H-1:ℕ):ℤ) := by unfold A B; omega
  have hh : (((H-1:ℕ):ℤ))^3+16*((H-1:ℕ):ℤ)<4*(q:ℤ) := by exact_mod_cast hH
  linarith [pow_le_pow_left₀ (add_pos hA hB).le hs 3]

/-- A sufficient condition approaching a factor 4^(1/3) longer than the
published horizon. It does not assume q ≡ 1 mod 8. -/
theorem no_triple {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : (H-1)^3+16*(H-1) < 4*q) (x : ℤ) : #(zeros q H x) ≤ 2 := by
  by_contra! hc
  obtain ⟨i,hi,j,hj,l,hl,a,b,c⟩ := two_lt_card.mp hc
  have h1 := root_shift hq hi hj a
  have h2 := root_shift hq hi hl b
  have h3 := root_shift hq hj hl c
  rcases lt_or_gt_of_ne h1 with h|h
  · rcases lt_or_gt_of_ne h3 with u|u
    · exact sorted_three hp hq hH hi hj hl h u
    rcases lt_or_gt_of_ne h2 with v|v
    · exact sorted_three hp hq hH hi hl hj v u
    · exact sorted_three hp hq hH hl hi hj v h
  · rcases lt_or_gt_of_ne h2 with u|u
    · exact sorted_three hp hq hH hj hi hl h u
    rcases lt_or_gt_of_ne h3 with v|v
    · exact sorted_three hp hq hH hj hl hi v u
    · exact sorted_three hp hq hH hl hj hi v h

/-- In particular the full cube-root window of Lemma 5.1 is valid. -/
theorem cube_root_window {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : H^3 ≤ q) (x : ℤ) : #(zeros q H x) ≤ 2 := by
  apply no_triple hp hq _ x
  by_cases h : H ≤ 2
  · interval_cases H <;> norm_num <;> omega
  have hm : 3 ≤ H := by omega
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 3+l-1=2+l by omega]
  nlinarith [Nat.zero_le (l^3)]

end
end TraceCorrelations
end
