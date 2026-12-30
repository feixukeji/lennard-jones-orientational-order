import Order.FullDrive
import Order.GraphEquality
import Order.LocalWallWork
import Order.GraphPrices
import Order.WallDepth

/-! The drift identity uses the centred test on the graph and the
reference field. Only a constant vector is lost on the common chart. -/
noncomputable section
open LJ Real Finset
open scoped Classical RealInnerProductSpace
namespace Orient.Vib.Pinned.Net
open Concrete FinVol Block Cpl

variable {b : Record} {p : Period} {y : b.Space} {l q r R T t e C A : ℝ} {G : Net b p y l q}
    {s : G.Sites} {m M L N n k : ℕ} {I : Finset (TestIndex b m)} {D : Finset Lattice}
    {ζ : Lattice → ℝ} {a : Params} {U : Correction} {v : Copies b}
    {f : Lattice → Fin N} {E : Vec (N*2) →ₗᵢ[ℝ] InputVec b} {h : Fin N ↪ Vib.Sites L}

set_option maxHeartbeats 1000000 in
theorem graph_work (hl : 0 < l) (pin : b.K.Nonempty)
    (fixed : b.K = univ.image (fun j => p.wrap (b.pin j))) (deep : 150*M ≤ G.distance s)
    (openP : G.openAt s M) (size : narrow D M) (live : D.Nonempty)
    (hr : 8*listRadius a*r ≤ M) (safe : Protected D (4*listRadius a*r) ζ)
    (full : G.allTests s D (4*listRadius a*r) r I) (read : G.Reads D s f E)
    (p₀ : Frame D L) (ref : Mod.Valid a U l e C L) (cov : Covers D f h p₀.base)
    (hb : 1 ≤ listRadius a) (pr : 1 ≤ r) (pos : 0 < weightSum D ζ)
    (big : R ≤ 2^n/(2*l)) (small : r ≤ 2^n/(2*l)) (cut : r ≤ 2^n) (le : M ≤ L)
    (path : MassPath (G.lattice (G.smoothEnergy false a U R T v n) a k I)) (ht : 0 < t)
    (z : Sample (b.free*2) (Mod.dim L)) :
    let V := path.chart ht E
    let W := ref.chart m k ht (Mod.embed h)
    let P := testPatch D M (√(2*t)) ζ (Block.field f (gap V W z))
    let X := placed p₀ f E z.1
    let Y := p₀.extend P
    let J := Mod.shortForm a U l r X (X-Y)
    let w₀ := p₀.wallWork a m k r ζ P (Mod.pack L X) - p₀.wallWork a m k r ζ P z.2
    let g := fun i => netDrift V W (graphTilt path t E) z (Block.coord D f i)
    let F := G.outerValues a U R r n k I D f E z.1
    let F' := p₀.remainderForce a U l m k r z.2
    (∃ w : Plane, ∀ v ∈ D, X (p₀.atSite v) - P v = (Mod.pack L).symm z.2 (p₀.atSite v) + w) ∧
    A*tested ζ P g = A*(J Y (p₀.testField ζ P) + w₀) +
      A*(√(2*t))^2*normSq (cutoff D ζ * Block.components D P) +
      tested ζ P (fun i => A*(F i-F' i)) := by
  intro V W P X Y J w₀ g F F'
  obtain ⟨⟨w,rel⟩,mass,drive⟩ := graph_equality (E := E) (m := m) (k := k) p₀ path
    ref cov ht z ζ pos M
  refine ⟨⟨w,rel⟩,?_⟩
  have refsize : r ≤ (L:ℝ)/4 := by
    linarith only [hr,pr,le_mul_of_one_le_left (zero_le_one.trans pr) hb,
      show (M:ℝ) ≤ L from Nat.cast_le.mpr le]
  have same := shifted_drive p₀ ref.margin ref.reg.choose_spec hb pr (Mod.shortLevels a L r)
    (fun _ hj => (mem_filter.mp hj).2) safe (X := X-Y) (Y := (Mod.pack L).symm z.2)
    (Z := p₀.testField ζ P) (p₀.supported_test ζ Y) w (fun i hi => by
      unfold Y
      rw [Pi.sub_apply,p₀.extend_on P hi]
      exact rel _ hi)
  have chord := Mod.short_drive ref.margin ref.reg.choose_spec r X (X-Y) (p₀.testField ζ P)
  rw [sub_sub_cancel,same] at chord
  have left := full_drive hl pin fixed deep openP size live hr safe full read p₀ ref.margin
    ref.reg.choose_spec hb pr ref.base big small cut le path ht z.1 P
  have rem : tested ζ P (fun i => A*(F i-F' i)) = A*(tested ζ P F - tested ζ P F') := by
    simp only [tested,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  change ⟪variation D f E ζ P,z.1⟫ - tested ζ P (p₀.value z.2) =
    normSq (cutoff D ζ * Block.components D P) at mass
  unfold g J w₀
  rw [drive,left,p₀.test_split (t := t) ref m k refsize,chord,rem,← mass,
    Real.sq_sqrt (by positivity)]
  unfold F F' X
  ring

end Orient.Vib.Pinned.Net
