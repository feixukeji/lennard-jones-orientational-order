import Order.RateCancellation
import Order.SeamOutput

/-! Smooth exchange cost with the actual two-end decomposition of §6.
The charge also works for the second exchange, when the first field
already has a periodic exterior. -/
noncomputable section
open LJ Filter
open scoped Classical
namespace Orient.Swap.Str
open Concrete

lemma strip_change {r : Run} {j R : ℕ} {p : Period} {ν : Channel} {x y u v : Seam}
    (hr : r.a.R j = R)
    (rates : previous r j p ν u + previous r j p ν v = previous r j p ν x + previous r j p ν y)
    (bits : excess r j p ν u + excess r j p ν v = excess r j p ν x + excess r j p ν y) :
    change (stripPart r j p ν ∘ common R) x y u v =
      change (planePart r j p ν ∘ common R) x y u v := by
  subst R
  rw [change,strip_identity,strip_identity,strip_identity,strip_identity,change]
  linarith only [rates,bits]

def SmoothExchange (r : Run) (C : ℝ) :=
  ∀ j, r.Input j → r.Spaced j → ∀ p : Period, r.a.radius j ≤ p.L → ∀ ν, 0 < r.Zo j p ν →
    ∀ q, r.reference j q → q.angle = r.fitAngle j p ν → r.Split j p q ν →
    SplitWith r j p q ν (stripPart r j p ν) ∧
    ∀ n, n+1 ≤ last r.a j → ∀ both x y u v,
      let R := r.a.R j
      Crossed r j p ν (n+1) both x y u v →
      change (stripPart r j p ν ∘ common R) x y u v ≤
        C/(width R (n+1):ℝ)^2*mass₂ (strips R (n+1) both) (x.field-y.field)+1

set_option maxHeartbeats 800000 in
theorem smooth_exchange (w : Window) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U,
      a.Thin U → SmoothExchange (run a U) C := by
  obtain ⟨C,pos,action⟩ := strip_smooth w
  refine ⟨C,pos,?_⟩
  filter_upwards [action,seam_paths w,End.seam_context w,End.periodic_weight w,
    drift_scale w,refill_scale w,strip_uniform w] with a smooth geometry context per d rs mesh'
  intro num valid cold U hu j hi sp p hp ν hz q ref ang split
  obtain ⟨c,scale⟩ := context num valid cold U j sp p q hp ref ν ang hz
  refine ⟨split_strip c hi (per num valid cold U hu j hi sp p q ν ref ang) scale,?_⟩
  intro n level both x y u v R swap
  have hw : 0 < width (a.R j) (n+1) := (mesh' num j n level both).1.trans_le (mesh_le ..)
  obtain ⟨m,lo,near,_⟩ := geometry num valid U j sp n level hw p ν both
  let r := run a U
  have inj (e) (he : e ∈ r.seams j p ν) :
      Set.InjOn (seamField r j p ν e) ↑(Ring (a.R j)) :=
    (annulus_sites (x := e.field) j p ν m lo (near e he)).1
  have sep (e) (he : e ∈ r.seams j p ν) : separated none a.η (ringCloud r j p ν e) := by
    have s := (annulus_sites (x := e.field) j p ν m lo (near e he)).2.1
    exact fun _ hx _ hy ne => lt_trans (by linarith only [m.eta]) (s _ hx _ hy ne)
  have bit := bit_cancel c rs d scale.2.1 split inj hw swap
  have rate := rate_cancel c d scale.2.1.1 scale.2.2.2.1 inj sep hw swap
  exact (strip_change (r := r) (j := j) (R := a.R j) (p := p) (ν := ν)
    rfl rate bit).trans_le (smooth num valid U j hi sp n level hw p ν both x y u v swap)

end Orient.Swap.Str
