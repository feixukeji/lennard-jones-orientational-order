import Orient.Swap.End.Price

/-! The three projections of a physical sewing. The entire annulus
and the inner two pieces use the centred lift. At the outer end the
last piece remains in its actual period. -/
noncomputable section
open LJ LJ.Local Finset Real
open scoped Classical ENNReal
namespace Orient.Swap.End
open Concrete

def commonSites (r : Run) (j : ℕ) (p : Period) (ν : Channel) (u : Patch) : Cloud :=
  sites (physical r.a j (r.spacing j) p ν u)
    ((inner (r.a.R j) ∪ body (r.a.R j)) ∪ outer (r.a.R j))

def coreSites (r : Run) (j : ℕ) (p : Period) (ν : Channel)
    (o : Bool) (D : Cloud) (u : Patch) : Cloud × Cloud :=
  let Y := physical r.a j (r.spacing j) p ν u
  (D ∪ sites Y (centreSet (r.a.R j) o), sites Y (inner (r.a.R j)))

def lastSites (r : Run) (j : ℕ) (p q : Period) (ν : Channel)
    (t : Bool) (u : Patch) : Cloud × Cloud :=
  let Y := physical r.a j (r.spacing j) p ν u
  (sites Y (outer (r.a.R j)), last ν (r.a.R j) (if t then q else p) Y t)

lemma sites_on_mask (a : Params) (j : ℕ) (l : ℝ) (p : Period) (ν : Channel)
    (u : Patch) (V : Finset Lattice) {P : ℕ → Prop}
    (m : ∀ v ∈ V, P (rad v)) :
    sites (physical a j l p ν (Run.mask P u)) V = sites (physical a j l p ν u) V := by
  refine image_congr (fun v hv => ?_)
  simp only [physical,Run.mask,ite_eq_left (m v hv)]

variable {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel} {e : Seam}

theorem mask_pieces (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (e : Seam) :
    let R := r.a.R j
    let s := raw R (seamField r j p ν e) e (pieces r j p q ν e).F
    commonSites r j p ν (annField R e.field) = s.ann ∧
      coreSites r j p ν e.oldCore e.core (innerField R e.field) = (s.D,s.I) ∧
      lastSites r j p q ν e.periodic (outerField R e.field) = (s.O,s.F) := by
  intro R s
  have inside : ∀ v ∈ (inner R ∪ body R) ∪ outer R, R ≤ rad v ∧ rad v < 5*R := by
    intro v hv
    simp only [mem_union,inner,body,outer,band_mem] at hv
    omega
  have core : ∀ v ∈ centreSet R e.oldCore, rad v < 2*R :=
    fun _ m => by have h := (band_mem.mp m).2.2; omega
  have part : ∀ v ∈ inner R, rad v < 2*R := fun _ m => (band_mem.mp m).2.2
  have far : ∀ v ∈ beyond R e.periodic, 9*R ≤ 2*rad v :=
    fun _ m => by have h := (band_mem.mp m).2.2; omega
  have endp : ∀ v ∈ outer R, 9*R ≤ 2*rad v := fun _ m => (band_mem.mp m).2.1
  refine ⟨?_,?_,?_⟩
  · rw [commonSites,annField,sites_on_mask _ _ _ _ _ _ _ inside,sites_union,sites_union]
    rfl
  · rw [coreSites,innerField,sites_on_mask _ _ _ _ _ _ _ core,
      sites_on_mask _ _ _ _ _ _ _ part]
    rfl
  · rw [lastSites,outerField,last,sites_on_mask _ _ _ _ _ _ _ endp,
      sites_on_mask _ _ _ _ _ _ _ far]
    rfl

theorem Context.read_parts (c : Context a U j p q ν) (he : e ∈ (run a U).seams j p ν) :
    let r := run a U
    let R := a.R j
    let b := seamPeriod p q e
    let z := centre R p ν
    let s := pieces r j p q ν e
    commonSites r j p ν (annField R e.field) = up b z s.ann ∧
      coreSites r j p ν e.oldCore e.core (innerField R e.field) = (up b z s.D,up b z s.I) ∧
      lastSites r j p q ν e.periodic (outerField R e.field) = (up b z s.O,s.F) := by
  intro r R b z s
  have h := mask_pieces r j p q ν e
  change commonSites r j p ν (annField R e.field) = (raw R (seamField r j p ν e) e s.F).ann ∧
    coreSites r j p ν e.oldCore e.core (innerField R e.field) =
      ((raw R (seamField r j p ν e) e s.F).D,(raw R (seamField r j p ν e) e s.F).I) ∧
    lastSites r j p q ν e.periodic (outerField R e.field) =
      ((raw R (seamField r j p ν e) e s.F).O,(raw R (seamField r j p ν e) e s.F).F) at h
  have eq : s.lift b z = raw R (seamField r j p ν e) e s.F := (c.lift_base he).1
  rw [← eq] at h
  simpa only [Parts.ann,Parts.lift,up_union] using h

end Orient.Swap.End
