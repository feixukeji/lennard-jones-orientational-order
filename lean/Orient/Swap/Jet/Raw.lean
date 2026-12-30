import Orient.Swap.Jet.Envelope
import Orient.Swap.Jet.Germ

/-! Remove Θ identically before differentiating. Whenever the old factor
is nonzero, the moved channel itself satisfies the hypotheses of the refill
bound. This holds even for a move outside the original separated sector. -/
noncomputable section
open LJ Set Filter Topology Orient.Concrete
open scoped Classical ENNReal
namespace Orient.Swap.Jet

def moved (r : Run) (j : ℕ) (p : Period) (z : Plane) (C : Cloud) (f : Patch) (u : Map) :
    Channel :=
  (z,Run.move p u C,fun i => if i ∈ r.band j then p.wrap (u (f i)) else 0)

def normalizer (r : Run) (j : ℕ) (p : Period) (z : Plane) (C : Cloud) (f : Patch) : Fun :=
  fun u => (r.Zn j p (moved r j p z C f u)).toReal

def raw (r : Run) (j : ℕ) (p : Period) (z : Plane) (t : ℝ)
    (C D : Cloud) (f : Patch) (A : Cloud) : Fun := fun u =>
  let c := Run.move p u C
  let d := Run.move p u D
  let ν := moved r j p z C f u
  r.a.κ*r.a.β*r.old j p ν A*r.refill j p ν d*r.gamma j p ν A *
    Real.exp (r.localH j p ν d - t*(r.exitRate j p (c ∪ A)-r.exitRate j p (c ∪ d)))

variable {a : Params} {U : Correction} {j : ℕ} {p : Period} {z : Plane}
  {C D A : Cloud} {f : Patch} {t : ℝ} {u : Map}

lemma moved_valid (hc : (run a U).sectorOK j p C) (hz : z ∈ p.domain)
    (pos : 0 < (run a U).old j p (moved (run a U) j p z C f u) A) :
    let r := run a U
    r.ChannelOK j p (moved r j p z C f u) ∧
      ∀ x ∈ A, x.1 ∈ r.polygon j p (moved r j p z C f u) := by
  intro r
  let ν := moved r j p z C f u
  obtain ⟨_,good⟩ := old_completion (a := a) (l := r.spacing) (p := p)
    (j := j) (ν := ν) (A := A) pos
  refine ⟨⟨hz,fun x hx y hy => good.1 _ (Finset.mem_union_left _ hx) _
    (Finset.mem_union_left _ hy),?_,?_⟩,good.2.2.2.1⟩
  · intro x hx
    refine ⟨(good.2.2.2.2.1 _ hx).1,?_⟩
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hx
    exact (hc.2 _ hb).2
  intro i hi hi'
  obtain ⟨x,hx,e⟩ := good.2.2.1.2.1 i ⟨hi,hi'⟩
  exact ⟨x,hx,e.symm⟩

lemma raw_on (hc : (run a U).sectorOK j p C) (hz : z ∈ p.domain)
    (nz : raw (run a U) j p z t C D f A u ≠ 0) :
    let r := run a U
    let ν := moved r j p z C f u
    r.ChannelOK j p ν ∧ 0 < r.old j p ν A ∧ 0 < r.refill j p ν (Run.move p u D) := by
  intro r ν
  have on := left_ne_zero_of_mul (left_ne_zero_of_mul nz)
  have pos : 0 < r.old j p ν A := lt_of_le_of_ne (old_nonneg a r.spacing j p ν A)
    (right_ne_zero_of_mul (left_ne_zero_of_mul on)).symm
  exact ⟨(moved_valid hc hz pos).1,pos,
    lt_of_le_of_ne (le_max_left _ _) (right_ne_zero_of_mul on).symm⟩

lemma raw_lower (hc : (run a U).sectorOK j p C) (hz : z ∈ p.domain)
    (four : (run a U).Four j) (hp : a.radius j ≤ p.L)
    (nz : raw (run a U) j p z t C D f A u ≠ 0) :
    let r := run a U
    Real.exp (-r.refillCost j) ≤ normalizer r j p z C f u := by
  intro r
  obtain ⟨ok,pos,_⟩ := raw_on hc hz nz
  obtain ⟨_,fin,_,lo,_⟩ := four p hp _ ok
  exact (ENNReal.ofReal_le_iff_le_toReal fin).mp (lo ⟨_,pos⟩)

theorem coeff_factor (c : a.Cold) (hc : (run a U).sectorOK j p C) (hz : z ∈ p.domain)
    (four : (run a U).Four j) (hp : a.radius j ≤ p.L) :
    let r := run a U
    r.coeff j p z t C D f A = fun u =>
      raw r j p z t C D f A u * (normalizer r j p z C f u)⁻¹ := by
  intro r
  ext u
  let ν := moved r j p z C f u
  have o : 0 ≤ r.old j p ν A := old_nonneg a r.spacing j p ν A
  rcases o.eq_or_lt with off | pos
  · simp only [Run.coeff,raw,show moved r j p z C f u = ν from rfl]
    change (if ∀ x ∈ A, x.1 ∈ r.polygon j p ν then
      r.a.κ*r.a.β*r.old j p ν A * r.cutoff j (r.Zn j p ν) * _ * _ * _ else 0) = _
    simp [← off]
  obtain ⟨ok,inside⟩ := moved_valid hc hz pos
  have cut := (cutoff_eq (r := r) c four hp ok ⟨_,pos⟩).1
  unfold Run.coeff
  dsimp only
  erw [ite_eq_left inside]
  unfold raw normalizer
  dsimp only
  rw [show r.cutoff j (r.Zn j p (z,Run.move p u C,
    fun i => if i ∈ r.band j then p.wrap (u (f i)) else 0)) = (r.Zn j p ν).toReal⁻¹ from cut]
  unfold ν moved
  ring

end Orient.Swap.Jet
