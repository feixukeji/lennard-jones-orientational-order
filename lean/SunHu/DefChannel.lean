import SunHu.DefRecovery
import SunHu.VibPin

/-! Connecting (4.9), (5.1), (6.3)–(6.4) to the channel comparison
and to the exceptional probability in the terminal period. -/
open MeasureTheory Real Filter Finset
open scoped ENNReal
noncomputable section
namespace SunHu.Defect

variable {b : Bounds} {β μ d : ℝ} {s : Stage b β μ} {j : ℕ} {book : Book β μ}
    {a : Constants}

/-- The complete ideal lattice of a stage. The per-site mass error,
rather than the pinned lower bound, is the input. -/
structure Ideal (s : Stage b β μ) (j : ℕ) where
  ι : Type
  [fi : Fintype ι]
  M : ℕ
  side : (M:ℝ) = b.g.M β j
  card : Fintype.card ι = M^2
  pin : Finset ι
  nonempty : pin.Nonempty
  ρ : (ι → LJ.Plane) → ℝ≥0∞
  measurable : Measurable ρ
  invariant : ∀ (v : ι → LJ.Plane) (z : LJ.Plane), ρ (v - fun _ => z) = ρ v
  positive : 0 < (Vib.massive M ρ).toReal
  finite : Vib.pinned pin ρ ≠ ⊤
  C : ℝ
  nn : 0 ≤ C
  static : ℝ
  limit : ℝ
  free : s.F (s.p.ell s.t) = static + limit
  comparison : |log (Vib.massive M ρ).toReal/(M:ℝ)^2-limit| ≤ Vib.massError C M

attribute [instance] Ideal.fi

namespace Ideal
variable (y : Ideal s j)
def logMass := log (Vib.ideal y.pin y.ρ y.M β μ (s.p.lat s.t) y.static)

theorem lower :
    s.reference j - 33*y.C*(1+log (b.g.M β j)) ≤ y.logMass := by
  have e := Vib.ideal_bound y.card y.nonempty y.measurable y.invariant y.positive
    y.finite y.comparison β μ (s.p.lat s.t) y.static
  rw [y.side] at e
  rw [Stage.reference,y.free]
  exact e

theorem volume_loss {r : ℝ} (h : 1 ≤ r) {K : ℝ} (cap : 3333*y.C ≤ K) :
    33*y.C*(1+log (100*r)) ≤ K*(1+log r) := by
  have n := y.nn
  have hi := log_nonneg h
  rw [Real.log_mul (by norm_num) (zero_lt_one.trans_le h).ne']
  have t : 1+log 100+log r ≤ 101*(1+log r) := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 100)]
  linarith [mul_le_mul_of_nonneg_left t n,
    mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 1+log r)]

theorem for_channel (r : b.Ready β d) (c : Compatible b d a)
    {K : ℝ} (cap : 3333*y.C ≤ K) :
    s.reference j-K*(1+log (Scale.R β a.B j)) ≤ y.logMass := by
  rw [c.1]
  exact (sub_le_sub_left (y.volume_loss (b.g.R_big r.large j) cap) _).trans y.lower

end Ideal

/-- If the selected old integral is positive, the supporting
exchanges supply a periodic output with recovery data. -/
def Transfers (s : Stage b β μ) (j : ℕ) (book : Book β μ)
    (y : Ideal s j) (lam K c Zo Zn : ℝ) :=
  let R := b.g.R β j
  0 ≤ Zo ∧ 0 ≤ Zn ∧ (0 < Zo → 0 < Zn ∧
    ∃ (N : ℕ) (A : ℕ → ℝ) (ε periodic C : ℝ),
      N+1 = Strips.length R ∧ ε ≤ c/4 ∧
      (∀ i ≤ N+1, 0 ≤ A i ∧ A i ≤ K*(β*R^((9:ℝ)/4))) ∧
      0 < C ∧ log C+2*log 100 ≤ K ∧
      Nonempty (PeriodicOutput book (C*(b.g.M β j)^2) periodic) ∧
      ∀ i < N, ∃ U V H E₁ E₂ : ℝ,
        log Zo + y.logMass - log 2 ≤ U+E₁ ∧
        U+y.logMass-log 2 ≤ V+E₂ ∧
        V ≤ log Zn+periodic+y.logMass-H ∧
        c*A i ≤ H+log 2 ∧
        E₁+E₂+3*log 2 ≤ K*Channel.loss β R lam*((i:ℝ)+3)^7 + ε*A (i+2))

theorem Encoded.exchanges (e : Encoded s j book) (r : b.Ready β d) (h : Compatible b d a)
    {y : Ideal s j} {K lam c Zo Zn : ℝ} (hk : 2 ≤ K) (cap : 3333*y.C ≤ K)
    (u : Transfers s j book y lam K c Zo Zn) :
    Channel.Exchanges β (Scale.R β a.B j) lam K c (Gain.saving a.c₀ a.c₂ β j) Zo Zn := by
  refine ⟨u.1,u.2.1,fun g => ?_⟩
  obtain ⟨v,N,A,ε,periodic,C,n,small,low,pos,room,⟨o⟩,t⟩ := u.2.2 g
  have out := e.output r h pos room hk o
  have pin := y.for_channel r h cap
  rw [h.1] at out pin ⊢
  exact ⟨v,N,A,ε,s.reference j,y.logMass,periodic,n,small,low,pin,out,t⟩

theorem Encoded.from_ideal (e : Encoded s j book) (r : b.Ready β d) (c : Compatible b d a)
    {Z : ℝ} (T : Trial) (p : 0 < Z) (id : T.fail = book.mass/Z)
    (y : Ideal s j) {D : ℝ} 
    (cap : 3333*y.C + D ≤ a.C)
    (depinned : y.logMass - D*(1+log (b.g.R β j)) ≤ log Z) :
    a.Exceptional β j T := by
  apply e.exceptional r c T p id
  rw [c.1]
  have lo := b.g.R_big r.large j
  have l := log_nonneg lo
  have h := log_le_log (zero_lt_one.trans_le lo)
    (show b.g.R β j ≤ Scale.size β b.g.B j by unfold Scale.size Geometry.R; linarith [r.large])
  have pin := y.volume_loss lo le_rfl
  have base := y.lower
  unfold Geometry.M at base
  linarith [mul_le_mul_of_nonneg_right cap (by positivity : 0 ≤ 1+log (b.g.R β j)),
    mul_le_mul_of_nonneg_left h a.cost.le]

end SunHu.Defect
