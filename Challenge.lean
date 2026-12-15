module

public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.LinearCombination

/-!
# Continuous normal factors on three quadratic traces

The independent statement file uses Mathlib only.
-/

open Finset Real Filter
open scoped Classical Topology
noncomputable section
namespace TraceCorrelations
@[expose] public section

/-- Shift and discriminand. Origins 0 through T−1 encode 2 through T+1. -/
abbrev Label := ℕ × ℤ

/-- The three discriminands. -/
def D : Finset ℤ := {-1,-2,2}

/-- Window of distinct labels. -/
def window (H : ℕ) := range H ×ˢ D

/-- Shifted argument of a quadratic. -/
def point (i : Label) (n : ℕ) := n+2+i.1

/-- Observation before applying a sign. -/
def obs (n : ℕ) (i : Label) := (((point i n : ℕ) : ℤ)^2-i.2).toNat

/-- Product over a nonempty Walsh test (also defined for the empty set). -/
def value (J : Finset Label) (n : ℕ) := ∏ i ∈ J, obs n i

/-- The odd-valuation mask, including the prescribed primes. -/
def mask (m : ℕ) := m.primeFactors.filter fun p => Odd (m.factorization p)

/-- Exterior square class, stored as its set of primes. -/
def cls (S : Finset ℕ) (m : ℕ) := mask m \ S

/-- Origins with a common exterior square class. -/
def fibre (T : ℕ) (S : Finset ℕ) (J : Finset Label) (b : Finset ℕ) :=
  (range T).filter fun n => cls S (value J n) = b

/-- Maximum multiplicity with zero returned for empty windows or samples. -/
def mult (H T : ℕ) (S : Finset ℕ) :=
  ((window H).powerset.erase ∅).sup fun J =>
    (range T).sup fun n => #(fibre T S J (cls S (value J n)))

/-- Each label other than the chosen one can contribute an exceptional prime. -/
def elim (i j : Label) : ℤ :=
  (j.2-i.2-((j.1:ℤ)-i.1)^2)^2-4*((j.1:ℤ)-i.1)^2*i.2

/-- A set of allowed prime factors common to all origins in one fibre. -/
def pool (S b : Finset ℕ) (J : Finset Label) (i : Label) :=
  S ∪ b ∪ (J.erase i).biUnion fun j => (elim i j).natAbs.primeFactors

/-- Subsets that can support a small squarefree number. -/
def small (P : Finset ℕ) (X : ℕ) :=
  (P.erase 0).powerset.filter fun A => (∏ p ∈ A, p) ≤ X

/-- Three-shift elimination polynomial in the gaps. -/
def triple (a b d e f : ℤ) := a*b*(a+b)+(a+b)*e-b*d-a*f

/-- Vanishing labels at a residue. The representative can be negative. -/
def zeros (q H : ℕ) (x : ℤ) :=
  (window H).filter fun i => (q:ℤ) ∣ (x+i.1)^2-i.2

/-- Sum over both copies of an interval. -/
def box (G : ℕ → ℕ → ℝ) (t d : ℕ) :=
  ∑ n ∈ Ico t (t+d), ∑ m ∈ Ico t (t+d), G n m

/-- Sum of the box functionals on the full dyadic tree, leaves included. -/
def tree (G : ℕ → ℕ → ℝ) (k : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℝ)
    (fun t => box G t 1)
    (fun j f t => box G t (2^(j+1)) + f t + f (t+2^j)) k

/-- Kernel of rank at most one. -/
def tensor (u : ℕ → ℝ) := fun n m : ℕ => u n*u m

/-- A rank-one kernel in each class. -/
def blocks {α : Type} (C : ℕ → α) (u : ℕ → ℝ) :=
  fun n m => if C n = C m then u n*u m else 0

/-- Arrays of prime signs, padded by arbitrary signs at unused indices. -/
def Binary (a : ℕ → ℝ) := ∀ p, a p = 1 ∨ a p = -1

/-- A multiplicative source on the positive integers. The value at zero is unused. -/
def Source (h : ℕ → ℝ) := (∀ m, 0<m → h m = 1 ∨ h m = -1) ∧
  ∀ m n, 0<m → 0<n → h (m*n) = h m * h n

/-- Product over the odd prime factors, in the sense of odd valuation. -/
def signAt (a : ℕ → ℝ) (m : ℕ) := ∏ p ∈ mask m, a p

/-- The set of coordinates bearing a minus sign. -/
def word (H : ℕ) (h : ℕ → ℝ) (n : ℕ) :=
  (window H).filter fun i => h (obs n i) = -1

/-- Negate just one prime sign (ineffective at a nonprime). -/
def flipAt (p : ℕ) (a : ℕ → ℝ) := fun q => if q=p then -a q else a q

/-- Table of signs attached to a pattern. -/
def coord (U : Finset Label) (i : Label) : ℝ := if i ∈ U then -1 else 1

/-- Walsh character indexed by a set of labels. -/
def walsh (U J : Finset Label) := ∏ i ∈ J, coord U i

/-- The target product word associated with a pair of observed words. -/
def xorWord (U V : Finset Label) := U \ V ∪ V \ U

/-- Nontrivial sign characters. -/
def probes (H : ℕ) := (window H).powerset.erase ∅

/-- The signs on a given row of the test. -/
def row (J : Finset Label) (a : ℕ → ℝ) (n : ℕ) := signAt a (value J n)

/-- Condition on the input word and on the remaining monomial. -/
def gram (S : Finset ℕ) (h a : ℕ → ℝ) (H : ℕ) (J : Finset Label) :=
  blocks (fun n => (word H h n, cls S (value J n))) (row J a)

/-- Conditional expectation of the prefix energy, evaluated without summing
over sign extensions. -/
def energy (S : Finset ℕ) (h a : ℕ → ℝ) (H k : ℕ) :=
  ∑ J ∈ probes H, tree (gram S h a H J) k 0

/-- Realized prefix energy for the full sign sequence. -/
def actual (h a : ℕ → ℝ) (H k : ℕ) :=
  ∑ J ∈ probes H, tree (blocks (word H h) (row J a)) k 0

/-- Per-scale normalizing factor before paying for the multiplicity. -/
def workFactor (H k : ℕ) := (#(probes H):ℝ)*(k+1)*2^k

/-- A deterministic order of prime decisions. Composite indices can be skipped. -/
def fixed (S : Finset ℕ) (r : ℕ) := S ∪ range r

/-- A batch opens just before the sign with this index is decided. -/
def opening (fast : Bool) (s : ℕ) := if fast then 4^s-1 else s

/-- In the faster schedule use the actual exterior classes after the delay. -/
def toll (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℝ :=
  if fast then (mult H (2^k) (fixed S (opening fast s)):ℝ)
  else 2^s*(mult H (2^k) S:ℝ)

/-- Normalize one test at its batch opening time. -/
def divisor (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℝ :=
  (workFactor H k * toll fast S s H k) * (2^H * (4*8^s))

/-- Conditional energy of one batch at a specified depth. -/
def bill (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s r : ℕ) :=
  ∑ i ∈ range (4^s), ∑ k ∈ range (2*4^s),
    energy (fixed S r) h a (i+1) k / divisor fast S s (i+1) k

/-- Reserve for a whole batch. -/
def reserve (s : ℕ) : ℝ := 1 / 2^(s+1)

/-- The batch is charged at face value until it opens. -/
def fee (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (s r : ℕ) :=
  if opening fast s < r then bill fast S h a s r else reserve s

/-- Finite decision criterion, including any as yet unused reserves. -/
def cost (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (r : ℕ) :=
  ∑ s ∈ range r, fee fast S h a s r

/-- A prescribed coordinate has only one child. -/
def other (S : Finset ℕ) (p : ℕ) (a : ℕ → ℝ) :=
  if p ∈ S then a else flipAt p a

/-- Keep the current padded sign on ties. -/
def decideNext (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℝ) (p : ℕ) :=
  if cost fast S h a (p+1) ≤ cost fast S h (other S p a) (p+1)
  then a else other S p a

/-- The table after resolving indices strictly below the given depth. -/
def table (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (r : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℝ) ξ (fun p a => decideNext fast S h a p) r

/-- Diagonal of the irrevocable decisions. -/
def chosen (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (p : ℕ) :=
  table fast S ξ h (p+1) p

/-- The first factor. -/
def F (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) := signAt (chosen fast S ξ h)

/-- The second factor is the pointwise product. -/
def G (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) (n : ℕ) := h n * F fast S ξ h n

/-- Admission of a target into a finite batch. -/
def fits (s H k : ℕ) := 0 < H ∧ H ≤ 4^s ∧ k < 2*4^s

/-- First batch containing the requested test, possibly with overshoot in one dimension. -/
def batch (H k : ℕ) := max (Nat.clog 4 H) (Nat.log 4 (2*k+1))

/-- All patterns as subsets of the labels. -/
def cube (H : ℕ) := (window H).powerset

/-- Number of patterns, used as a real normalization. -/
def size (H : ℕ) : ℝ := 2^(3*H)

/-- Empirical word law of a source. -/
def empirical (H N : ℕ) (h : ℕ → ℝ) (V : Finset Label) : ℝ :=
  (∑ n ∈ range N, if word H h n = V then (1:ℝ) else 0) / N

/-- Joint empirical word law. -/
def joint (H N : ℕ) (f g : ℕ → ℝ) (U V : Finset Label) : ℝ :=
  (∑ n ∈ range N, if word H f n = U ∧ word H g n = V then (1:ℝ) else 0) / N

/-- Coupling obtained with an independent uniform mask. -/
def coupling (H : ℕ) (ν : Finset Label → ℝ) (U V : Finset Label) :=
  ν (xorWord U V) / size H

/-- Total variation of two tables on the pair cube. -/
def tv (H : ℕ) (u v : Finset Label → Finset Label → ℝ) :=
  (∑ U ∈ cube H, ∑ V ∈ cube H, |u U V - v U V|) / 2

/-- Total variation of two word laws. -/
def tvOne (H : ℕ) (u v : Finset Label → ℝ) :=
  (∑ U ∈ cube H, |u U - v U|) / 2

/-- The error measured in Theorem 1.3. -/
def errorTV (H N : ℕ) (f g h : ℕ → ℝ) :=
  tv H (joint H N f g) (coupling H (empirical H N h))

/-- The same residual in the coordinates of the first factor and product. -/
def residual (H N : ℕ) (f h : ℕ → ℝ) (U V : Finset Label) :=
  joint H N f h U V - empirical H N h V / size H

/-- Walsh sum over a single input word. -/
def sample (H N : ℕ) (a h : ℕ → ℝ) (V J : Finset Label) :=
  ∑ n ∈ range N, if word H h n = V then row J a n else 0

/-- The prescribed set to which the arithmetic estimate is applied. -/
def chargedSet (fast : Bool) (S : Finset ℕ) (H k : ℕ) :=
  if fast then fixed S (opening fast (batch H k)) else S

/-- Upper endpoint for the horizons used by decision p. -/
def reach (fast : Bool) (p : ℕ) :=
  if fast then 4^Nat.log 4 (p+1) else 4^p

/-- Largest integer that might have to be factored in order to read the
input for decisions up to and including p. -/
def query (fast : Bool) (p : ℕ) :=
  max p ((2^(2*reach fast p-1) + reach fast p)^2+2)

/-- Agreement in a cylinder of prime coordinates. -/
def agree (B : ℕ) (h h' : ℕ → ℝ) := ∀ p ≤ B, Nat.Prime p → h p = h' p

/-- Uniform word frequency at every fixed horizon. -/
def Normal (f : ℕ → ℝ) :=
  ∀ H : ℕ, 0<H → ∀ U ∈ cube H,
    Tendsto (fun N => empirical H N f U) atTop (𝓝 (1/size H))

/-- Finite multiplication of rational prime values. -/
def qSign (a : ℕ → ℚ) (m : ℕ) := ∏ p ∈ mask m, a p

/-- Lift a rational array to the proof model. -/
def liftQ (a : ℕ → ℚ) := fun p => (a p : ℝ)

/-- The rational input pattern. -/
def qWord (H : ℕ) (h : ℕ → ℚ) (n : ℕ) :=
  (window H).filter fun i => h (obs n i) = -1

/-- Compute a conditional kernel entry. -/
def qGram (S : Finset ℕ) (h a : ℕ → ℚ) (H : ℕ) (J : Finset Label) (n m : ℕ) :=
  if (qWord H h n, cls S (value J n)) = (qWord H h m, cls S (value J m))
  then qSign a (value J n) * qSign a (value J m) else 0

/-- Rational sum over a dyadic cell. -/
def qBox (K : ℕ → ℕ → ℚ) (t d : ℕ) :=
  ∑ n ∈ Ico t (t+d), ∑ m ∈ Ico t (t+d), K n m

/-- Rational sum over the full tree of dyadic cells. -/
def qTree (K : ℕ → ℕ → ℚ) (k : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → ℚ)
    (fun t => qBox K t 1)
    (fun j f t => qBox K t (2^(j+1)) + f t + f (t+2^j)) k

/-- Rational conditional energy. -/
def qEnergy (S : Finset ℕ) (h a : ℕ → ℚ) (H k : ℕ) :=
  ∑ J ∈ probes H, qTree (qGram S h a H J) k 0

/-- Multiplicity charge in exact arithmetic. -/
def qToll (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℚ :=
  if fast then (mult H (2^k) (fixed S (opening fast s)):ℚ)
  else 2^s*(mult H (2^k) S:ℚ)

/-- Cost denominator. -/
def qDivisor (fast : Bool) (S : Finset ℕ) (s H k : ℕ) : ℚ :=
  ((#(probes H):ℚ)*(k+1)*2^k * qToll fast S s H k) * (2^H * (4*8^s))

/-- Exact, finite evaluation of the contributions due. -/
def qCost (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℚ) (r : ℕ) :=
  ∑ s ∈ range r, if opening fast s < r then
    ∑ i ∈ range (4^s), ∑ k ∈ range (2*4^s),
      qEnergy (fixed S r) h a (i+1) k / qDivisor fast S s (i+1) k
    else 1 / 2^(s+1)

/-- Alternative sign, respecting the prescription. -/
def qOther (S : Finset ℕ) (p : ℕ) (a : ℕ → ℚ) :=
  if p ∈ S then a else fun i => if i=p then -a i else a i

/-- A finite program, with an exact rational comparison at every step. -/
def qTable (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℚ) (r : ℕ) :=
  ((List.range r).foldl (fun st p =>
    let a := st.1
    let b := qOther S p a
    if qCost fast S h a (p+1) ≤ qCost fast S h b (p+1) then (a,()) else (b,()))
    (ξ,())).1

/-- False codes +1, true codes -1. Read only primes within a given bound. -/
def peek (B : ℕ) (b : ℕ → Bool) (p : ℕ) : ℚ :=
  if p ≤ B ∧ Nat.Prime p then (if b p then -1 else 1) else 1

/-- Executable prime query for both factors. The first bit array is the
prescription, padded by +1, and the second is the oracle. -/
def execute (fast : Bool) (S : Finset ℕ) (a b : ℕ → Bool) (p : ℕ) :=
  let ξ : ℕ → ℚ := fun t => if t ∈ S then (if a t then -1 else 1) else 1
  let h := qSign (peek (query fast p) b)
  let y := qTable fast S ξ h (p+1) p
  (y,h p*y)

/-- Rational prescription with a fixed exterior padding. -/
def padded (S : Finset ℕ) (a : ℕ → Bool) (t : ℕ) : ℚ :=
  if t ∈ S then (if a t then -1 else 1) else 1

/-- Average the realized tree over the next r fair keep-or-flip decisions
starting at index p. A prescribed index gives two identical contributions. -/
def fair (S : Finset ℕ) (h : ℕ → ℝ) (H k r : ℕ) :=
  Nat.rec (motive:=fun _ => ℕ → (ℕ → ℝ) → ℝ)
    (fun _ a => actual h a H k)
    (fun _ f p a => (f (p+1) a + f (p+1) (other S p a))/2) r

/-- There are three coordinates for each shift. -/
theorem Results.width  (H : ℕ) : #(window H) = 3*H := by sorry

/-- The natural observation represents the positive integer quadratic. -/
theorem Results.obs_ok  {i : Label} (hi : i.2 ∈ D) (n : ℕ) :
    0 < obs n i ∧ (obs n i : ℤ) = (point i n : ℤ)^2-i.2 := by sorry

/-- A test product is always positive on the window. -/
theorem Results.value_pos  {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) (n : ℕ) :
    0 < value J n := by sorry

/-- Strip an odd-valuation mask to obtain a square. -/
theorem Results.mask_decompose  {m : ℕ} (hm : 0 < m) :
    ∃ b : ℕ, 0 < b ∧ b^2*(∏ p ∈ mask m, p) = m := by sorry

/-- A common mask makes the product square. -/
theorem Results.mask_pair  {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (e : mask m = mask n) :
    ∃ z : ℕ, z^2 = m*n := by sorry

/-- A single trace has no repeated square class within a dyadic shell. -/
theorem Results.dyadic_gap  {x y d z : ℤ} (hd : d ∈ D) (hx : 2 ≤ x) (hy : x < y)
    (hz : 0 ≤ z) (e : z^2 = (x^2-d)*(y^2-d)) : 2*x < y := by sorry

/-- The shell index and the full mask identify the origin. -/
theorem Results.shell_injective  {i : Label} (hd : i.2 ∈ D) :
    Function.Injective (fun n => (mask (obs n i), Nat.log 2 (point i n))) := by sorry

/-- A common divisor of two observations divides the resultant. -/
theorem Results.divided_pair  {x s d e q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+s)^2-e) :
    q ∣ (e-d-s^2)^2-4*s^2*d := by sorry

/-- Common prime support is confined to the resultant. -/
theorem Results.elim_dvd  {i j : Label} {p n : ℕ} (hi : i.2 ∈ D) (hj : j.2 ∈ D)
    (h : p ∣ obs n i) (g : p ∣ obs n j) : p ∣ (elim i j).natAbs := by sorry

/-- Distinct labels have a nonzero resultant. -/
theorem Results.elim_zero  {i j : Label} (hi : i.2 ∈ D) (hj : j.2 ∈ D) (h : elim i j = 0) :
    i = j := by sorry

/-- A window bound for the nonzero resultants. -/
theorem Results.elim_le  {H : ℕ} {i j : Label} (hi : i ∈ window H) (hj : j ∈ window H) :
    (elim i j).natAbs ≤ (H+2)^4 := by sorry

/-- Elimination for three consecutive gaps. -/
theorem Results.triple_dvd  {x a b d e f q : ℤ} (h : q ∣ x^2-d) (k : q ∣ (x+a)^2-e)
    (l : q ∣ (x+a+b)^2-f) : q ∣ triple a b d e f := by sorry

/-- Cubic bounds retaining the actual span. -/
theorem Results.triple_bounds  {a b d e f : ℤ} (ha : 0<a) (hb : 0<b)
    (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D) :
    (a*b-4)*(a+b) ≤ triple a b d e f ∧
    4*triple a b d e f ≤ (a+b)^3+16*(a+b) := by sorry

/-- One integer contains every exceptional resultant. -/
theorem Results.short_table  : ∀ a ∈ Icc 1 4, ∀ b ∈ Icc 1 4,
    ∀ d ∈ D, ∀ e ∈ D, ∀ f ∈ D, triple a b d e f = 0 →
      ((e-d-a^2)^2-4*a^2*d).natAbs ∣ 4896 := by sorry

/-- The exceptional resultants have no prime divisor above seventeen. -/
theorem Results.escaped  {q : ℕ} (hp : q.Prime) (hq : 17<q) : ¬q ∣ 4896 := by sorry

/-- A triple collision of span s forces s³ + 16s ≥ 4q. -/
theorem Results.triple_span  {x a b d e f : ℤ} {q : ℕ} (hp : q.Prime) (hq : 17<q)
    (ha : 0<a) (hb : 0<b) (hd : d ∈ D) (he : e ∈ D) (hf : f ∈ D)
    (h : (q:ℤ) ∣ x^2-d) (k : (q:ℤ) ∣ (x+a)^2-e) (l : (q:ℤ) ∣ (x+a+b)^2-f) :
    4*(q:ℤ) ≤ (a+b)^3+16*(a+b) := by sorry

/-- A sufficient condition approaching a factor 4^(1/3) longer than the
published horizon. It does not assume q ≡ 1 mod 8. -/
theorem Results.no_triple  {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : (H-1)^3+16*(H-1) < 4*q) (x : ℤ) : #(zeros q H x) ≤ 2 := by sorry

/-- In particular the full cube-root window of Lemma 5.1 is valid. -/
theorem Results.cube_root_window  {q H : ℕ} (hp : q.Prime) (hq : 17<q)
    (hH : H^3 ≤ q) (x : ℤ) : #(zeros q H x) ≤ 2 := by sorry

/-- One label can use only primes in the common pool. -/
theorem Results.in_pool  {H n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) :
    mask (obs n i) ⊆ pool S (cls S (value J n)) J i := by sorry

/-- The same pool covers the entire fibre. -/
theorem Results.pool_fibre  {H T n : ℕ} {J : Finset Label} {i : Label} {S b : Finset ℕ}
    (hJ : J ⊆ window H) (hi : i ∈ J) (hn : n ∈ fibre T S J b) :
    mask (obs n i) ∈ small (pool S b J i) ((T+H+2)^2) := by sorry

/-- An injection into a dyadic index and a small subset. -/
theorem Results.small_fibre  {H T : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S b : Finset ℕ) :
    #(fibre T S J b) ≤ #(small (pool S b J i) ((T+H+2)^2)) * (Nat.log 2 (T+H)+1) := by sorry

/-- A uniform bound for the size of the prime pool. -/
theorem Results.pool_size  {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T) :
    #(pool S (cls S (value J n)) J i) ≤ #S + 18*H*(Nat.log 2 (T+H+2)+1) := by sorry

/-- A finite Rankin estimate for subsets of prescribed product size. -/
theorem Results.rankin  (P : Finset ℕ) (X : ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(small P X) : ℝ) ≤ (X:ℝ)^s * exp (y+1+#P / y^s) := by sorry

/-- A quantitative estimate for each exterior class. -/
theorem Results.fibre_rankin  {H T n : ℕ} {J : Finset Label} {i : Label}
    (hJ : J ⊆ window H) (hi : i ∈ J) (S : Finset ℕ) (hn : n ∈ range T)
    {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (#(fibre T S J (cls S (value J n))) : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) := by sorry

/-- An explicit finite estimate for maximum multiplicity. -/
theorem Results.mult_rankin  (H T : ℕ) (S : Finset ℕ) {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y) :
    (mult H T S : ℝ) ≤
      ((T+H+2:ℝ)^2)^s * exp (y+1+((#S:ℝ)+18*H*(Nat.log 2 (T+H+2)+1:ℝ))/y^s) *
      (Nat.log 2 (T+H)+1:ℝ) := by sorry

/-- A convenient exponential form of the multiplicity estimate. -/
theorem Results.mult_envelope  {H T : ℕ} {S : Finset ℕ} {s y : ℝ} (hs : 0 ≤ s) (hy : 0 < y)
    (hT : 2 ≤ T) (hH : H ≤ T) (hl : 1 ≤ log T)
    (ha : (#S:ℝ)+180*H*log T ≤ y*y^s) :
    (mult H T S:ℝ) ≤ (4:ℝ)^(2*s)*T^(2*s) * exp (2*y+1) * (10*log T) := by sorry

/-- Uniform power-log extension of Lemma 6.1. Neither prime set nor horizon
is required to be chosen before the observation scale. -/
theorem Results.power_windows  {g ε : ℝ} (hg : 0 ≤ g) (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, ∀ H : ℕ, (H:ℝ) ≤ (log T)^g →
      ∀ S : Finset ℕ, (#S:ℝ) ≤ (log T)^g*log T →
        (mult H T S:ℝ) ≤ (T:ℝ)^(2*g+ε) := by sorry

/-- The maximum lies between one and the sample size. -/
theorem Results.mult_bounds  {T H : ℕ} (S : Finset ℕ) (hT : 0<T) (hH : 0<H) :
    1 ≤ mult H T S ∧ mult H T S ≤ T := by sorry

/-- The conclusion of Lemma 6.1 for all subpower functions of log T,
including fixed windows and arbitrary powers of log log T. -/
theorem Results.subpower_windows  (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : ∀ r : ℝ, 0 < r → ∀ᶠ T : ℕ in atTop, (H T:ℝ) ≤ (log T)^r)
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε := by sorry

/-- Fixed windows have subpower multiplicity. -/
theorem Results.fixed_windows  (H : ℕ) (S : Finset ℕ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult H T S:ℝ) ≤ (T:ℝ)^ε := by sorry

/-- The original moving-window conclusion of Lemma 6.1. -/
theorem Results.moving_windows  (H : ℕ → ℕ) (S : Finset ℕ)
    (hH : (fun T => (H T:ℝ)) =o[atTop] (fun T => log (log T)))
    {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ T : ℕ in atTop, (mult (H T) T S:ℝ) ≤ (T:ℝ)^ε := by sorry

/-- Linear box bounds sum over dyadic levels. -/
theorem Results.tree_bound  {G : ℕ → ℕ → ℝ} {B : ℝ} {T : ℕ}
    (h : ∀ t d, t+d ≤ T → box G t d ≤ d*B) (k t : ℕ) (ht : t+2^k ≤ T) :
    tree G k t ≤ (k+1:ℝ)*2^k*B := by sorry

/-- The dyadic tree respects the binary averaging identity. -/
theorem Results.tree_pair  {G F L : ℕ → ℕ → ℝ} (h : ∀ n m, G n m + F n m = 2 * L n m)
    (k t : ℕ) : tree G k t + tree F k t = 2 * tree L k t := by sorry

/-- One tree controls every prefix. -/
theorem Results.dyadic_prefix  (u : ℕ → ℝ) {N k : ℕ} (h : N ≤ 2^k) (t : ℕ) :
    (∑ n ∈ Ico t (t+N), u n)^2 ≤ (k+1:ℝ)*tree (tensor u) k t := by sorry

/-- Class sums satisfy the same prefix inequality. -/
theorem Results.dyadic_classes  {α : Type} {C : ℕ → α} {A : Finset α}
    (hC : ∀ n, C n ∈ A) (u : ℕ → ℝ) {k N : ℕ} (h : N ≤ 2^k) :
    (∑ a ∈ A, (∑ n ∈ range N, if C n = a then u n else 0)^2) ≤
      (k+1:ℝ)*tree (blocks C u) k 0 := by sorry

/-- Odd-prime evaluation preserves the two possible signs. -/
theorem Results.sign_binary  {a : ℕ → ℝ} (ha : Binary a) : Binary (signAt a) := by sorry

/-- The extension is completely multiplicative on positive integers. -/
theorem Results.sign_source  {a : ℕ → ℝ} (ha : Binary a) : Source (signAt a) := by sorry

/-- Extension agrees on primes. -/
theorem Results.sign_prime  (a : ℕ → ℝ) {p : ℕ} (hp : p.Prime) : signAt a p = a p := by sorry

/-- Effect of a single flip on a product. -/
theorem Results.sign_flip  (p : ℕ) (a : ℕ → ℝ) (m : ℕ) :
    signAt (flipAt p a) m = if p ∈ mask m then -signAt a m else signAt a m := by sorry

/-- Walsh characters test the parity of observation products. -/
theorem Results.tests  {H : ℕ} {J : Finset Label} (hJ : J ⊆ window H) {h : ℕ → ℝ} (hh : Source h)
    (n : ℕ) : walsh (word H h n) J = h (value J n) := by sorry

/-- Exact count of nontrivial tests. -/
theorem Results.probes_card  (H : ℕ) : #(probes H) = 2^(3*H)-1 := by sorry

/-- All conditional energies are nonnegative. -/
theorem Results.energy_pos  (S : Finset ℕ) (h a : ℕ → ℝ) (H k : ℕ) :
    0 ≤ energy S h a H k := by sorry

/-- Bound for the initial conditional energy. -/
theorem Results.normalized  (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a) (H k : ℕ) :
    energy S h a H k ≤ workFactor H k * mult H (2^k) S := by sorry

/-- The two sign extensions average to the parent. -/
theorem Results.branch  {p : ℕ} {S : Finset ℕ} (hp : p ∉ S) (h a : ℕ → ℝ) (H k : ℕ) :
    energy (insert p S) h a H k + energy (insert p S) h (flipAt p a) H k =
      2*energy S h a H k := by sorry

/-- The price of delaying a test by a fixed number of decisions. -/
theorem Results.delayed  (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ} (ha : Binary a)
    (r H k : ℕ) :
    energy (fixed S r) h a H k ≤ workFactor H k * ((2:ℝ)^r * mult H (2^k) S) := by sorry

/-- Conditional energy agrees with the realized value at a finite depth. -/
theorem Results.settled  {H k r : ℕ} {a b : ℕ → ℝ}
    (h : ℕ → ℝ) (S : Finset ℕ) (hr : (2^k+H+2)^2 < r)
    (he : ∀ p < r, a p = b p) :
    energy (fixed S r) h a H k = actual h b H k := by sorry

/-- The reserve covers each newly activated batch. -/
theorem Results.bill_bound  (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (s : ℕ) :
    bill fast S h a s (opening fast s) ≤ reserve s := by sorry

/-- The branching identity includes prescribed steps. -/
theorem Results.energy_children  (S : Finset ℕ) (h a : ℕ → ℝ) (p H k : ℕ) :
    energy (fixed S (p+1)) h a H k + energy (fixed S (p+1)) h (other S p a) H k =
      2*energy (fixed S p) h a H k := by sorry

/-- A newly reserved fee pays for either calendar. -/
theorem Results.cost_children  (fast : Bool) (S : Finset ℕ) (h : ℕ → ℝ) {a : ℕ → ℝ}
    (ha : Binary a) (p : ℕ) :
    cost fast S h a (p+1) + cost fast S h (other S p a) (p+1) ≤
      2*(cost fast S h a p + reserve p) := by sorry

/-- The running cost never exceeds the finite sum of reserves. -/
theorem Results.no_drift  (fast : Bool) (S : Finset ℕ) {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ)
    (p : ℕ) : cost fast S h (table fast S ξ h p) p ≤ ∑ s ∈ range p, reserve s := by sorry

/-- A decided coordinate cannot be changed later. -/
theorem Results.frozen  (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℝ) {q r : ℕ} (hqr : q < r) :
    table fast S ξ h r q = chosen fast S ξ h q := by sorry

/-- Prescribed coordinates are always respected. -/
theorem Results.honored  (fast : Bool) {S : Finset ℕ} (ξ h : ℕ → ℝ) {q : ℕ} (hq : q ∈ S) :
    chosen fast S ξ h q = ξ q := by sorry

/-- Both factors are sources with their prescribed product and prime signs. -/
theorem Results.factors  (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Source (F fast S ξ h) ∧ Source (G fast S ξ h) ∧
    (∀ p ∈ S, Nat.Prime p → F fast S ξ h p = ξ p) ∧
    ∀ m, 0<m → F fast S ξ h m * G fast S ξ h m = h m := by sorry

/-- Each activated test has a permanent bound. -/
theorem Results.realized  {s H k : ℕ} (hw : fits s H k) (fast : Bool) (S : Finset ℕ)
    {ξ : ℕ → ℝ} (hξ : Binary ξ) (h : ℕ → ℝ) :
    actual h (chosen fast S ξ h) H k ≤ divisor fast S s H k := by sorry

/-- The batch formula includes the requested test. -/
theorem Results.batch_covers  {H : ℕ} (hH : 0<H) (k : ℕ) : fits (batch H k) H k := by sorry

/-- Uniform control of the overshoot. -/
theorem Results.batch_limit  (H k : ℕ) :
    4^(batch H k) ≤ max (2^H) (2*(k+1)) ∧ 4^(batch H k) ≤ max (4*H+1) (2*(k+1)) := by sorry

/-- A second estimate for the overshoot. -/
theorem Results.batch_square  {H : ℕ} (hH : 0<H) (k : ℕ) :
    (16:ℝ)^(batch H k) ≤ 2^(2*H)*(k+1:ℝ)^2 := by sorry

/-- Walsh orthogonality. -/
theorem Results.orthogonal  {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ cube H, walsh U J * walsh V J = if U=V then size H else 0 := by sorry

/-- Character inversion for one word. -/
theorem Results.walsh_delta  {H : ℕ} {U V : Finset Label} (hu : U ∈ cube H) (hv : V ∈ cube H) :
    ∑ J ∈ probes H, walsh U J * walsh V J = (if U=V then size H else 0)-1 := by sorry

/-- Exact finite Parseval identity. -/
theorem Results.parseval  (H : ℕ) (a : Finset Label → ℝ) :
    (∑ U ∈ cube H, (∑ J ∈ probes H, walsh U J*a J)^2) =
    size H * ∑ J ∈ probes H, a J^2 := by sorry

/-- Applying the same sign mask twice is the identity. -/
theorem Results.xor_cancel  (U V : Finset Label) : xorWord U (xorWord U V) = V := by sorry

/-- Each sign translation permutes the cube. -/
theorem Results.xor_sum  {H : ℕ} {U : Finset Label} (hu : U ∈ cube H) (g : Finset Label → ℝ) :
    (∑ V ∈ cube H, g (xorWord U V)) = ∑ V ∈ cube H, g V := by sorry

/-- Products of sources act on words by symmetric difference. -/
theorem Results.word_mul  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H n : ℕ) :
    word H (fun m => h m*f m) n = xorWord (word H f n) (word H h n) := by sorry

/-- Reindex the joint empirical table. -/
theorem Results.law_recode  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ)
    (U V : Finset Label) :
    joint H N f (fun m => h m*f m) U (xorWord U V) = joint H N f h U V := by sorry

/-- The uniform masking error is unchanged by recoding. -/
theorem Results.error_recode  {f h : ℕ → ℝ} (hf : Source f) (hh : Source h) (H N : ℕ) :
    errorTV H N f (fun m => h m*f m) h =
      (∑ V ∈ cube H, ∑ U ∈ cube H, |residual H N f h U V|) / 2 := by sorry

/-- The canonical coupling preserves total variation exactly. -/
theorem Results.coupling_isometry  (H : ℕ) (ν ρ : Finset Label → ℝ) :
    tv H (coupling H ν) (coupling H ρ) = tvOne H ν ρ := by sorry

/-- Nonconstant characters expand one residual. -/
theorem Results.expand_residual  {H N : ℕ} (hN : 0<N) {a : ℕ → ℝ} (ha : Binary a) (h : ℕ → ℝ)
    {U : Finset Label} (hu : U ∈ cube H) (V : Finset Label) :
    (∑ J ∈ probes H, walsh U J * sample H N a h V J) =
      size H*N*residual H N (signAt a) h U V := by sorry

/-- The dyadic energy bounds all prefix samples simultaneously. -/
theorem Results.sample_total  {H N k : ℕ} (hN : N ≤ 2^k) (h a : ℕ → ℝ) :
    (∑ V ∈ cube H, ∑ J ∈ probes H, (sample H N a h V J)^2) ≤ (k+1:ℝ)*actual h a H k := by sorry

/-- Total variation by Parseval and the prefix energy. -/
theorem Results.discrepancy  {H N k : ℕ} (hN : 0<N) (ht : N ≤ 2^k) {a h : ℕ → ℝ}
    (ha : Binary a) (hh : Source h) :
    (2*N*errorTV H N (signAt a) (fun n => h n*signAt a n) h)^2 ≤
      size H * ((k+1:ℝ)*actual h a H k) := by sorry

/-- Exact squared error bound at an arbitrary admissible batch. -/
theorem Results.exact_ticket  {H N k s : ℕ} (hN : 0<N) (ht : N ≤ 2^k) (hs : fits s H k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (2*N*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      size H*((k+1:ℝ)*divisor fast S s H k) := by sorry

/-- Explicit majorant for the batch normalization. -/
theorem Results.divisor_bound  (fast : Bool) (S : Finset ℕ) {H : ℕ} (hh : 0 < H) (k : ℕ) :
    size H*((k+1:ℝ)*divisor fast S (batch H k) H k) ≤
      4*(2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k)) := by sorry

/-- A finite bound at any enclosing scale. -/
theorem Results.finite_selector  {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    ((N:ℝ)*errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H)*(k+1:ℝ)^4*2^k*mult H (2^k) (chargedSet fast S H k) := by sorry

/-- Improved explicit bound on the doubled dyadic scale. -/
theorem Results.enclosing  {H N k : ℕ} (hH : 0<H) (hN : 0<N) (ht : N ≤ 2^k) (hl : 2^k ≤ 2*N)
    (fast : Bool) (S : Finset ℕ) {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F fast S ξ h) (G fast S ξ h) h)^2 ≤
      2^(9*H+2)*(k+1:ℝ)^4*mult H (2^k) (chargedSet fast S H k)/(2:ℝ)^k := by sorry

/-- The activated primes fit the moving prescription bound. -/
theorem Results.charge_limit  (fast : Bool) (S : Finset ℕ) (H k : ℕ) :
    #(chargedSet fast S H k) ≤ #S + (4*H+1+2*(k+1)) := by sorry

/-- Stronger uniform rate. For every power-log horizon with exponent g below
one half both schedules give an error of at most N to the power g−1/2+t.
The threshold is independent of the window, the prescription and the input. -/
theorem Results.uniform_selector  {g t : ℝ} (hg : 0 ≤ g) (ht : 0<t) (hu : g+t < 1/2) (S : Finset ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ H : ℕ, 0<H → (H:ℝ) ≤ (log N)^g →
      ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
        errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(g+t-1/2) := by sorry

/-- In particular, no sequence of horizons needs to be supplied to the rule. -/
theorem Results.subpower_selector  (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : ∀ r : ℝ, 0 < r → ∀ᶠ N : ℕ in atTop, (H N:ℝ) ≤ (log N)^r)
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by sorry

/-- Uniform rate at a fixed horizon. -/
theorem Results.fixed_selector  {H : ℕ} (hH : 0<H) (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV H N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by sorry

/-- Theorem 1.3 with the moving-window hypothesis of Corollary 7.4,
for two explicit calendars. The threshold is common to all input sources. -/
theorem Results.moving_selector  (H : ℕ → ℕ) (hH : ∀ N, 0<H N)
    (hu : (fun N => (H N:ℝ)) =o[atTop] (fun N => log (log N)))
    (S : Finset ℕ) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (fast : Bool) (ξ h : ℕ → ℝ), Binary ξ → Source h →
      errorTV (H N) N (F fast S ξ h) (G fast S ξ h) h ≤ (N:ℝ)^(-1/2+ε) := by sorry

/-- A delayed batch has horizon at most the prime index plus one. -/
theorem Results.faster  (p : ℕ) : reach true p ≤ p+1 := by sorry

/-- The query bound covers every active observation. -/
theorem Results.active_obs  {fast : Bool} {p s k H n : ℕ} {i : Label} (he : opening fast s ≤ p)
    (hH : H ≤ 4^s) (hk : k < 2*4^s) (hn : n < 2^k) (hi : i ∈ window H) :
    obs n i ≤ query fast p := by sorry

/-- A deterministic bound on all relevant prime queries. -/
theorem Results.finite_use  {fast : Bool} {p : ℕ} {h h' : ℕ → ℝ}
    (hh : Source h) (hg : Source h') (e : agree (query fast p) h h') (S : Finset ℕ)
    (ξ : ℕ → ℝ) :
    agree p (F fast S ξ h) (F fast S ξ h') ∧ agree p (G fast S ξ h) (G fast S ξ h') := by sorry

/-- Empirical word mass equals one. -/
theorem Results.mass_one  (H : ℕ) {N : ℕ} (hN : 0<N) (h : ℕ → ℝ) :
    (∑ U ∈ cube H, empirical H N h U) = 1 := by sorry

/-- First marginal of the joint empirical distribution. -/
theorem Results.joint_first  (H N : ℕ) (f g : ℕ → ℝ) (U : Finset Label) :
    (∑ V ∈ cube H, joint H N f g U V) = empirical H N f U := by sorry

/-- Second marginal of the joint empirical distribution. -/
theorem Results.joint_second  (H N : ℕ) (f g : ℕ → ℝ) (V : Finset Label) :
    (∑ U ∈ cube H, joint H N f g U V) = empirical H N g V := by sorry

/-- First marginal of the synchronous target is uniform. -/
theorem Results.coupling_first  {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν U V) = 1 / size H := by sorry

/-- Second marginal of the synchronous target is uniform. -/
theorem Results.coupling_second  {H : ℕ} {ν : Finset Label → ℝ} (hν : (∑ V ∈ cube H, ν V) = 1)
    {U : Finset Label} (hu : U ∈ cube H) :
    (∑ V ∈ cube H, coupling H ν V U) = 1 / size H := by sorry

/-- Both calendars track the empirical target. -/
theorem Results.tends_zero  {H : ℕ} (hH : 0<H) (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Tendsto (fun N => errorTV H N (F fast S ξ h) (G fast S ξ h) h) atTop (𝓝 0) := by sorry

/-- Normality of both factors needs no limit law for the input. -/
theorem Results.both_normal  (fast : Bool) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    Normal (F fast S ξ h) ∧ Normal (G fast S ξ h) := by sorry

/-- Convergence along any sequence tending to infinity transfers to the
joint law. Taking the identity gives ordinary convergence. -/
theorem Results.joint_of_input  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ν : Finset Label → ℝ}
    (hn : ∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) :
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (coupling H ν U V)) := by sorry

/-- Conversely a converging joint law determines the input limit along
the very same sequence. One row suffices. -/
theorem Results.input_of_joint  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    {ρ : Finset Label → Finset Label → ℝ}
    (hr : ∀ U ∈ cube H, ∀ V ∈ cube H,
      Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) :
    (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ρ ∅ V * size H))) ∧
    ∀ U ∈ cube H, ∀ V ∈ cube H,
      ρ U V = coupling H (fun W => ρ ∅ W * size H) U V := by sorry

/-- Proposition 8.1 as an equivalence for an arbitrary candidate joint law.
No limit assumption on the given source. -/
theorem Results.cluster_iff  {H : ℕ} {f g h : ℕ → ℝ}
    (he : Tendsto (fun N => errorTV H N f g h) atTop (𝓝 0))
    {j : ℕ → ℕ} (hj : Tendsto j atTop atTop)
    (ρ : Finset Label → Finset Label → ℝ) :
    (∀ U ∈ cube H, ∀ V ∈ cube H, Tendsto (fun k => joint H (j k) f g U V) atTop (𝓝 (ρ U V))) ↔
    ∃ ν : Finset Label → ℝ,
      (∀ V ∈ cube H, Tendsto (fun k => empirical H (j k) h V) atTop (𝓝 (ν V))) ∧
      ∀ U ∈ cube H, ∀ V ∈ cube H, ρ U V = coupling H ν U V := by sorry

/-- Product-topology continuity for both output prime-sign arrays,
tested on every family of sources continuous at the input primes. -/
theorem Results.continuous_selection  {X : Type} [TopologicalSpace X] {h : X → ℕ → ℝ}
    (hh : ∀ x, Source (h x)) (hc : ∀ p, Nat.Prime p → Continuous (fun x => h x p))
    (fast : Bool) (S : Finset ℕ) (ξ : ℕ → ℝ) :
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => F fast S ξ (h x) p) ∧
    Continuous (fun x (p : {n : ℕ // Nat.Prime n}) => G fast S ξ (h x) p) := by sorry

/-- Rational evaluation agrees with conditional energy. -/
theorem Results.cast_energy  (S : Finset ℕ) (h a : ℕ → ℚ) (H k : ℕ) :
    (qEnergy S h a H k : ℝ) = energy S (liftQ h) (liftQ a) H k := by sorry

/-- The rational score is exactly the real score at every depth, even for
nonbinary arrays. In particular all tie decisions are identical. -/
theorem Results.cast_cost  (fast : Bool) (S : Finset ℕ) (h a : ℕ → ℚ) (r : ℕ) :
    (qCost fast S h a r : ℝ) = cost fast S (liftQ h) (liftQ a) r := by sorry

/-- Exact correspondence between the program and the infinite construction
at each finite depth. -/
theorem Results.cast_table  (fast : Bool) (S : Finset ℕ) (ξ h : ℕ → ℚ) (r : ℕ) :
    liftQ (qTable fast S ξ h r) = table fast S (liftQ ξ) (liftQ h) r := by sorry

/-- The rational program uses positive exterior padding. -/
theorem Results.padded_binary  (S : Finset ℕ) (a : ℕ → Bool) : Binary (liftQ (padded S a)) := by sorry

/-- Both executable answers, read as real numbers, are the selected signs.
It suffices that the oracle is correct at primes up to the explicit bound. -/
theorem Results.execute_correct  (fast : Bool) (S : Finset ℕ) (a b : ℕ → Bool)
    {p : ℕ} (hp : Nat.Prime p) {h : ℕ → ℝ} (hh : Source h)
    (hb : ∀ q ≤ query fast p, Nat.Prime q → h q = if b q then -1 else 1) :
    ((execute fast S a b p).1 : ℝ) = F fast S (liftQ (padded S a)) h p ∧
    ((execute fast S a b p).2 : ℝ) = G fast S (liftQ (padded S a)) h p := by sorry

/-- First query in the delayed schedule. -/
theorem Results.first_use  : query true 2 = 11 := by sorry

/-- The next batch on the delayed schedule runs up to k = 7. -/
theorem Results.second_use  : query true 3 = 17426 := by sorry

/-- Exact evaluation of a uniform average over all free signs, starting
with an arbitrary prefix. It stabilizes at the displayed explicit cutoff. -/
theorem Results.conditional_energy  {H k p r : ℕ} (hr : (2^k+H+2)^2 < p+r)
    (S : Finset ℕ) (h a : ℕ → ℝ) :
    fair S h H k r p a = energy (fixed S p) h a H k := by sorry

/-- Lemma 7.1, with explicit finite expectation rather than an unspecified
probability model. The rational computation also gives the exact value. -/
theorem Results.uniform_normalization  {H k r : ℕ} (hr : (2^k+H+2)^2 < r)
    (S : Finset ℕ) (h : ℕ → ℚ) {a : ℕ → ℚ} (ha : Binary (liftQ a)) :
    fair S (liftQ h) H k r 0 (liftQ a) = (qEnergy S h a H k:ℝ) ∧
    fair S (liftQ h) H k r 0 (liftQ a) ≤ workFactor H k * mult H (2^k) S := by sorry

/-- Total variation is at most one. -/
theorem Results.error_le_one  (H : ℕ) {N : ℕ} (hN : 0<N) (f g h : ℕ → ℝ) :
    errorTV H N f g h ≤ 1 := by sorry

/-- The slow calendar attains a sharper squared bound with the unchanged
prescription S. No pilot parameter or uncomputed tail is used. -/
theorem Results.finite_uniform  {H N : ℕ} (hH : 0<H) (hN : 0<N) (S : Finset ℕ)
    {ξ h : ℕ → ℝ} (hξ : Binary ξ) (hh : Source h) :
    (errorTV H N (F false S ξ h) (G false S ξ h) h)^2 ≤
    min 1 (2^(9*H+2)*(Nat.clog 2 N+1:ℝ)^4*mult H (2^(Nat.clog 2 N)) S/(2:ℝ)^(Nat.clog 2 N)) := by sorry

end
end TraceCorrelations
end
