import Order.ShortPairs
import Order.UniformMode

/-! The short-pair estimate with a threshold independent of the cutoff.
The alignment tolerance is chosen after the cutoff. -/
noncomputable section
open LJ Real Finset Filter
namespace Orient.Vib.Pinned
open Concrete

theorem pair_bounds (w : Window) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℝ, 1 ≤ s → ∃ δ > 0,
      ∀ᶠ a in table w, ∀ {ι : Type} [Fintype ι] {N : ℕ} {l : ℝ} {Z X : ι → Patch},
        l ∈ FinVol.interval a.w → Consistent N Z X → radius s ≤ N → Aligned N l δ Z →
        ∀ U : ι → Patch,
        c*nearest X ≤ deriv (deriv (pairLine a Z X U s)) 0 ∧
          deriv (deriv (pairLine a Z X U s)) 0 ≤ C*nearest X := by
  obtain ⟨c,C,hc,hC,base⟩ := uniform_mode w
  have ep : 0 < c/8 := by positivity
  obtain ⟨ρ,pos,fee⟩ := continuation_bound w ep
  refine ⟨c/2,C+c,by positivity,by positivity,?_⟩
  intro s hs
  obtain ⟨τ,pt,bound⟩ := aligned_budget w ep hs
  refine ⟨min ρ τ,lt_min pos pt,?_⟩
  have fixed : ∀ᶠ a in table w, a.w = w :=
    table_iff.mpr (.of_forall fun _ => .of_forall fun _ => fun _ _ _ _ _ _ =>
      .of_forall fun _ => .of_forall fun _ _ _ => rfl)
  filter_upwards [fee,fixed] with a h e
  intro ι _ N l Z X mem con size fit U
  have err := h mem con hs size (fun i v m => (fit i v m).trans (min_le_left ..)) U
  rw [e] at mem
  have exactForm := bound con size mem (fun i v m => (fit i v m).trans (min_le_right ..))
  obtain ⟨x,y⟩ := base mem con hs size
  have nn : 0 ≤ nearest X := orbit_nn _ _
  constructor <;> linarith only [x,y,(abs_le.mp err).1,(abs_le.mp err).2,
    (abs_le.mp exactForm).1,(abs_le.mp exactForm).2,mul_nonneg hc.le nn]

end Orient.Vib.Pinned
