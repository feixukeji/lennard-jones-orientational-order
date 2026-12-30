import Order.TowardPin
import Order.RoutedForms

/-! The directed pairs not assigned to a common lattice list are grouped
by physical length in the mean configuration. A weight allows for the
six choices of first spoke. Each root uses one copy of each partner. -/
noncomputable section
open LJ Real Finset
open scoped Classical
namespace Orient.Vib.Pinned
open Concrete

variable {b : Record} {p : Period} {y : b.Space} {l T : ℝ}

def value (b : Record) (u : b.Space) : b.Label → Plane := Sum.elim (fun _ => 0) u

def jump (b : Record) (i j : b.Label) (u : b.Space) := value b u j - value b u i

lemma jump_linear (i j : b.Label) (u v : b.Space) (t : ℝ) :
    jump b i j (u+t • v) = jump b i j u+t • jump b i j v := by
  cases i <;> cases j <;> simp [jump,value,smul_sub] <;> abel

lemma jump_smooth (i j : b.Label) : ContDiff ℝ 6 (jump b i j) := by
  cases i <;> cases j <;> unfold jump value <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> fun_prop

def closePin (p : Period) (b : Record) (y : b.Space) (T : ℝ) (i : b.Label) : Prop :=
  ∃ z ∈ b.K, sepDist p (b.pos y i) z < 1024*T

structure Shell (b : Record) where
  pairs : Finset (b.Label × b.Label)
  shift : b.Label → b.Label → Lattice
  weight : b.Label → b.Label → ℝ

namespace Shell
variable (S : Shell b)

def displacement (p : Period) (y : b.Space) (e : b.Label × b.Label) :=
  b.pos y e.2 - b.pos y e.1 + p.shift (S.shift e.1 e.2)

def valid (p : Period) (y : b.Space) (T : ℝ) :=
  ∀ e ∈ S.pairs, S.weight e.1 e.2 ∈ Set.Icc (0:ℝ) 1 ∧
    ‖S.displacement p y e‖ ∈ Set.Ico T (2*T) ∧
    closePin p b y T e.1 ∧ closePin p b y T e.2

def energy (a : Params) (p : Period) (y : b.Space) (u : b.Space) :=
  (∑ e ∈ S.pairs, S.weight e.1 e.2 * pair a (S.displacement p y e) (jump b e.1 e.2 u))/2

lemma valid.near {S : Shell b} (h : S.valid p y T) {e : b.Label × b.Label} (he : e ∈ S.pairs) :
    sepDist p (b.pos y e.2) (b.pos y e.1) < 2*T :=
  (p.sep_le _ _ (S.shift e.1 e.2)).trans_lt (h _ he).2.1.2

end Shell

def countFactor (d : ℝ) := (32/d+5)^2 + 169

def valueFactor (d : ℝ) := (1+10240/d)*(32768/d+5)^2*2

def bill (p : Period) (b : Record) (y : b.Space) (T : ℝ) (u : b.Space) (i : b.Label) :=
  if closePin p b y T i then ‖value b u i‖^2 else 0

lemma bill_nn (p : Period) (b : Record) (y : b.Space) (T : ℝ) (u : b.Space) (i : b.Label) :
    0 ≤ bill p b y T u i := by unfold bill; split <;> positivity

lemma bill_sum (p : Period) (b : Record) (y : b.Space) (T : ℝ) (u : b.Space) :
    ∑ i, bill p b y T u i = ∑ i ∈ shallow p b y (1024*T), ‖u i‖^2 := by
  rw [Fintype.sum_sum_type]
  simp only [bill,closePin,value,Sum.elim_inl,Sum.elim_inr,norm_zero,ne_eq,OfNat.ofNat_ne_zero,
    not_false_eq_true,zero_pow,ite_self,sum_const_zero,zero_add,shallow,sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : ∃ x ∈ b.K, sepDist p (y i) x < 1024 * T <;> simp [Record.pos,h]

end Orient.Vib.Pinned
