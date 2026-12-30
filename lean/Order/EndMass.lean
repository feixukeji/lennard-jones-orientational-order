import Order.SeamContext
import Order.LayoutWeights
import Order.RateSums

/-! The common part includes the local bit and rate functions. Their
mixed differences vanish by finite range; artificial boundaries cancel
in the two increments. The prescribed subtraction contains no exterior
bit factors. -/
noncomputable section
open LJ Real Set Filter
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

def commonPart (r : Run) (j : ℕ) (p : Period) (ν : Channel) (u : Patch) :=
  -localLog r j p (commonSites r j p ν u)

def corePart (r : Run) (j : ℕ) (p : Period) (ν : Channel) (o : Bool) (D : Cloud) (u : Patch) :=
  let X := coreSites r j p ν o D u;
  -(localLog r j p (X.1 ∪ X.2) - localLog r j p X.2)

def lastPart (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (t : Bool) (u : Patch) :=
  let b := if t then q else p
  let X := lastSites r j p q ν t u
  let O := down b X.1
  let Z := charged r j p ν t X.2
  prescribedLog r j p ν t - (physicalLog r j b (O ∪ X.2) (O ∪ Z)-localLog r j p X.1)

private lemma combine {x y u v w d m : ℝ} (a : |x+y-d| ≤ m/3)
    (b : |y-(u+v+w)| ≤ m/3) : |x-(-u + -v + (d-w))| ≤ m := by
  rw [abs_le] at *
  constructor <;> linarith

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}

theorem Context.mass_parts (c : Context a U j p q ν) (hi : (run a U).Input j)
    (ref : referenceSeam (run a U) j p q ν) (scale : endScale a j) :
    let r := run a U
    ∀ e ∈ r.seams j p ν,
      |unpinned r j p q ν e - (commonPart r j p ν (annField (a.R j) e.field) +
        corePart r j p ν e.oldCore e.core (innerField (a.R j) e.field) +
        lastPart r j p q ν e.periodic (outerField (a.R j) e.field))| ≤ a.margin j := by
  intro r e he
  let s := pieces r j p q ν e
  let b := seamPeriod p q e
  let z := centre (a.R j) p ν
  let R := a.R j
  obtain ⟨cost,br,hd,range,large,mp⟩ := scale
  obtain ⟨sub,approx⟩ := c.seam_log cost hi ref he
  have h := c.seam_layout ref he
  have charge := c.layout_weights hi cost br hd range (c.usable e) (c.long e) h sub
    (c.layout_prior range large mp (c.long e) h)
  have dom (x) (hx : x ∈ s.O) : x.1 ∈ b.domain :=
    h.dom _ (Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_union_left _ hx))))
  have undo := down_up z dom
  obtain ⟨common,core,last⟩ := c.read_parts he
  change |unpinned r j p q ν e - (commonPart r j p ν (annField R e.field) +
    corePart r j p ν e.oldCore e.core (innerField R e.field) +
    lastPart r j p q ν e.periodic (outerField R e.field))| ≤ a.margin j
  have cm : commonSites r j p ν (annField R e.field) = up b z s.ann := common
  have co : coreSites r j p ν e.oldCore e.core (innerField R e.field) =
    (up b z s.D,up b z s.I) := core
  have la : lastSites r j p q ν e.periodic (outerField R e.field) = (up b z s.O,s.F) := last
  simp only [commonPart,corePart,lastPart,cm,co,la,← up_union,
    show (if e.periodic then q else p) = b from rfl,undo]
  exact combine approx charge

theorem Context.end_mass (c : Context a U j p q ν) (hi : (run a U).Input j)
    (ref : referenceSeam (run a U) j p q ν) (scale : endScale a j) :
    EndMass (run a U) j p q ν :=
  ⟨commonPart (run a U) j p ν,corePart (run a U) j p ν,lastPart (run a U) j p q ν,
    c.mass_parts hi ref scale⟩

theorem mass_uniform : Uniform D fun r _ => ∀ j, r.Input j → r.Spaced j →
    ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, 0 < r.Zo j p ν →
    ∀ q, r.reference j q → q.angle = r.fitAngle j p ν → EndMass r j p q ν := by
  intro w
  filter_upwards [periodic_weight w,seam_context w] with a periodic context
  intro n v cold U hu j hi sp p hp ν pos q ref angle
  obtain ⟨c,scale⟩ := context n v cold U j sp p q hp ref ν angle pos
  exact c.end_mass hi (periodic n v cold U hu j hi sp p q ν ref angle) scale

end Orient.Swap.End
