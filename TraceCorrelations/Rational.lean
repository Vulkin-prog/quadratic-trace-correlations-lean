module

public import TraceCorrelations.Cluster

/-! # An executable oracle algorithm over the rationals -/
open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
public section


theorem cast_sign (a : ℕ → ℚ) : liftQ (qSign a) = signAt (liftQ a) := by
  ext m
  simp [signAt,liftQ,qSign]

theorem cast_word (H : ℕ) (h : ℕ → ℚ) (n : ℕ) : qWord H h n = word H (liftQ h) n := by
  apply filter_congr
  intro i _
  unfold liftQ
  norm_cast

theorem cast_gram (S : Finset ℕ) (h a : ℕ → ℚ) (H : ℕ) (J : Finset Label) (n m : ℕ) :
    (qGram S h a H J n m : ℝ) = gram S (liftQ h) (liftQ a) H J n m := by
  unfold qGram gram blocks row
  rw [cast_word,cast_word, ← cast_sign]
  simp [liftQ,apply_ite (fun x : ℚ => (x:ℝ))]

theorem cast_box (K : ℕ → ℕ → ℚ) (t d : ℕ) :
    (qBox K t d : ℝ) = box (fun n m => (K n m : ℝ)) t d := by
  simp [qBox,box]

theorem cast_tree (K : ℕ → ℕ → ℚ) (k t : ℕ) :
    (qTree K k t : ℝ) = tree (fun n m => (K n m : ℝ)) k t := by
  induction k generalizing t with
  | zero => exact cast_box _ _ _
  | succ j ih =>
    rw [show qTree K (j+1) t = qBox K t (2^(j+1)) + qTree K j t + qTree K j (t+2^j) from rfl,
      tree_succ,Rat.cast_add,Rat.cast_add,cast_box,ih,ih]

theorem cast_energy (S : Finset ℕ) (h a : ℕ → ℚ) (H k : ℕ) :
    (qEnergy S h a H k : ℝ) = energy S (liftQ h) (liftQ a) H k := by
  simp only [qEnergy,energy,Rat.cast_sum,cast_tree,cast_gram]

theorem cast_divisor (fast : Bool) (S : Finset ℕ) (s H k : ℕ) :
    (qDivisor fast S s H k : ℝ) = divisor fast S s H k := by
  cases fast <;> simp [qDivisor,qToll,divisor,toll,workFactor]

/-- The rational score is exactly the real score at every depth, even for
nonbinary arrays. In particular all tie decisions are identical. -/
theorem cast_cost (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℚ) (r : ℕ) :
    (qCost fast S h a r : ℝ) = cost fast S (liftQ h) (liftQ a) r := by
  simp [apply_ite (fun x : ℚ => (x:ℝ)),qCost,cost,fee,bill,reserve,cast_energy,cast_divisor]

theorem cast_other (S : Finset ℕ) (p : ℕ) (a : ℕ → ℚ) :
    liftQ (qOther S p a) = other S p (liftQ a) := by
  ext i
  by_cases hp : p ∈ S <;> simp [apply_ite (fun x : ℚ => (x:ℝ)),liftQ,other,qOther,hp,flipAt]

/-- Exact correspondence between the program and the infinite construction
at each finite depth. -/
theorem cast_table (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℚ) (r : ℕ) :
    liftQ (qTable fast S ξ h r) = table fast S (liftQ ξ) (liftQ h) r := by
  induction r with
  | zero => rfl
  | succ p ih =>
    let a := qTable fast S ξ h p
    let b := qOther S p a
    rw [table_succ,← ih,decideNext,← cast_other,← cast_cost,← cast_cost]
    simp only [Rat.cast_le]
    rw [qTable,List.range_succ,List.foldl_append]
    change liftQ (if qCost fast S h a (p+1) ≤ qCost fast S h b (p+1) then (a,()) else (b,())).1 = _
    rw [apply_ite Prod.fst,apply_ite (liftQ)]

end
end TraceCorrelations
end
