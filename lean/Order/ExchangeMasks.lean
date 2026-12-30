import Order.EndMass
import Order.StripSmooth

noncomputable section
open LJ Real
open scoped Classical
namespace Orient.Swap.Str
open Concrete

def stripPart (r : Run) (j : ℕ) (p : Period) (ν : Channel) (u : Patch) :=
  End.commonPart r j p ν u - ((r.middle j p ν u).map (fun z => (wall z).toReal)).sum

def ringCloud (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  End.sites (seamField r j p ν e) (Ring (r.a.R j))

def previous (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  End.prior r j p (End.down p (ringCloud r j p ν e))

def excess (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :=
  End.bitPlane r j (ringCloud r j p ν e) + barriers r j p ν e.field

lemma strip_identity (r : Run) (j : ℕ) (p : Period) (ν : Channel) (e : Seam) :
    (stripPart r j p ν ∘ common (r.a.R j)) e.field =
      (planePart r j p ν ∘ common (r.a.R j)) e.field +
        previous r j p ν e - excess r j p ν e := by
  simp only [Function.comp_apply,stripPart,End.commonPart,End.localLog,planePart,previous,
    excess,barriers,common_sites,ringCloud,seamField]
  ring

theorem split_strip {a : Params} {U : Correction} {j : ℕ} {p q : Period} {ν : Channel}
    (c : End.Context a U j p q ν) (hi : (run a U).Input j)
    (ref : End.referenceSeam (run a U) j p q ν) (scale : End.endScale a j) :
    let r := run a U
    SplitWith r j p q ν (stripPart r j p ν) := by
  intro r
  let R := a.R j
  refine ⟨fun o D F => End.corePart r j p ν o D F + (supplied R o false).card * log a.β,
    fun t F => End.lastPart r j p q ν t F +
      (((supplied R true t).card:ℝ)-(Ring R).card)*log a.β +
      (if t then pinEnergy R (Run.periodField (a.M j) F) else 0),fun e he => ?_⟩
  dsimp only [stripPart,barriers]
  rw [weight_terms he,sub_add_cancel]
  refine le_trans (le_of_eq ?_) (c.mass_parts hi ref scale e he)
  simp only [insideEnd,outsideEnd,common,annField,innerField,outerField,R,Ring,
    show (run a U).a = a from rfl,show r = run a U from rfl]
  congr 1
  abel

end Orient.Swap.Str
