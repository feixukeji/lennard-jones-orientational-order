import Order.PathGeometry
import Order.StripPaths
import Order.PhysicalAnnulus
import Order.AnnulusSites

/-! The smooth comparison for the physical plane energy of the
common cloud. The ideal affine term cancels pointwise between the
two fields. No differentiability of a gate or a past rate is used. -/
noncomputable section
open LJ Filter Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def planePart (r : Run) (j : ℕ) (p : Period) (ν : Channel) (u : Patch) :=
  let X := End.commonSites r j p ν u;
  -(planeH r.a (r.U j) X + r.a.β*r.a.μ*X.card + End.hardLog r.a.η none X)

variable {a : Params} {U : Correction} {j k : ℕ} {p : Period} {ν : Channel}
    {both : Bool} {x y u v : Seam}

lemma plane_affine (hi : (run a U).Input j) (m : Vib.Margin a ((run a U).spacing j))
    (lo : 4*a.η < (run a U).spacing j)
    (near : ∀ x ∈ (run a U).seams j p ν, ringClose a ((run a U).spacing j)
      (Ring (a.R j)) (restrict (Ring (a.R j)) x.field)) :
    let r := run a U
    let S := Ring (a.R j)
    ∃ (F : (S → Plane) →ₗ[ℝ] ℝ) (c : ℝ), ∀ e ∈ r.seams j p ν,
      (planePart r j p ν ∘ common (a.R j)) e.field =
      (annulusEnergy r j ∘ common (a.R j)) e.field + F (restrict S e.field) + c := by
  intro r S
  let l := r.spacing j
  obtain ⟨F,c,aff⟩ := pair_affine (S := S) m
  refine ⟨F,c-a.β*a.μ*S.card,fun e he => ?_⟩
  have pos : 0 < l := by linarith only [m.eta,lo]
  let d := min 1 (l/2)
  have gap : 2*d ≤ l := by linarith only [min_le_right (1:ℝ) (l/2)]
  have sep := (ring_spatial m (by unfold d; positivity : 0 < d) (min_le_left ..) gap
    (near _ he)).1
  have reg : Regular a.η (a.minL j) (r.U j) := (hi.1 j le_rfl).1
  have g := physical_annulus (x := e.field) j p ν reg sep m.eta
  have facts := annulus_sites (x := e.field) j p ν m lo (near _ he)
  have mask := (energy_restrict (a.R j) (annulusEnergy r j) e.field).symm
  erw [annulus_finite r j] at mask
  rw [mask,Function.comp_apply,planePart]
  erw [common_sites r j p ν e.field]
  change -(planeH a (r.U j) (End.sites (physical a j l p ν e.field) S) +
    a.β*a.μ*(End.sites (physical a j l p ν e.field) S).card +
    End.hardLog a.η none (End.sites (physical a j l p ν e.field) S)) =
    ringEnergy a (r.U j) l S (restrict S e.field) + F (restrict S e.field) + _
  rw [facts.2.2.1,facts.2.2.2,add_zero,neg_add,g,aff _ (near e he),ringEnergy]
  ring

lemma plane_change (hi : (run a U).Input j) (m : Vib.Margin a ((run a U).spacing j))
    (lo : 4*a.η < (run a U).spacing j)
    (near : ∀ e ∈ (run a U).seams j p ν, ringClose a ((run a U).spacing j)
      (Ring (a.R j)) (restrict (Ring (a.R j)) e.field))
    (swap : Crossed (run a U) j p ν k both x y u v) :
    let r := run a U
    change (planePart r j p ν ∘ common (a.R j)) x y u v =
      change (annulusEnergy r j ∘ common (a.R j)) x y u v := by
  intro r
  obtain ⟨F,c,h⟩ := plane_affine hi m lo near
  have sum : u.field+v.field = x.field+y.field := by
    rw [swap.field₁,swap.field₂]
    ext1 i
    simp only [exchange,White.blend,Pi.smul_apply,Pi.add_apply,scale,Pi.sub_apply]
    module
  have lin := congrArg (fun t => F (restrict (Ring (a.R j)) t)) sum
  simp only [map_add] at lin
  rw [change,h _ swap.ha,h _ swap.hb,h _ swap.hx,h _ swap.hy,change]
  linarith only [lin]

private lemma smooth_cost_at {r : Run} {G : Patch → ℝ} {R : ℕ} {C : ℝ}
    (hR : r.a.R j = R) (swap : Crossed r j p ν k both x y u v)
    (h : Paths R k both G x.field y.field
      ((C*mass₂ (strips R k both) (x.field-y.field)+1)/6)) :
    change (G ∘ common R) x y u v ≤ C*mass₂ (strips R k both) (x.field-y.field)+1 := by
  subst R
  exact smooth_cost swap h

set_option maxHeartbeats 600000 in
theorem strip_smooth (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in table w, Numeric a → a.Valid → ∀ U j,
      (run a U).Input j → (run a U).Spaced j →
      ∀ n, n+1 ≤ last a j → 0 < width (a.R j) (n+1) → ∀ p ν both x y u v,
      let r := run a U
      let R := a.R j
      Crossed r j p ν (n+1) both x y u v →
      change (planePart r j p ν ∘ common R) x y u v ≤
        C/(width R (n+1):ℝ)^2*mass₂ (strips R (n+1) both) (x.field-y.field)+1 := by
  obtain ⟨C,hc,paths⟩ := strip_paths w
  refine ⟨C,hc,?_⟩
  filter_upwards [paths,seam_paths w] with a bound geometry
  intro num valid U j hi sp n level hw p ν both x y u v r R swap
  obtain ⟨m,l,near,close⟩ := geometry num valid U j sp n level hw p ν both
  have path := bound num valid U j hi sp n level hw p ν both x swap.hx y swap.hy
    (close x swap.hx y swap.hy)
  have cost := smooth_cost_at (R := R) (r := r) (j := j) (G := annulusEnergy r j)
    (C := C/(width R (n+1):ℝ)^2) rfl swap path
  exact (plane_change (a := a) (U := U) (j := j) (p := p) (ν := ν) hi m l near swap).trans_le cost

end Orient.Swap.Str
