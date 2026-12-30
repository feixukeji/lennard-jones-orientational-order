import Order.StarJets
import Orient.Swap.Loc.Embedding
import Order.OldTestJetsFit
import Order.OldTestJetsWindow
import Order.OldTestJetsMotion

noncomputable section
open LJ LJ.Local Set Filter Topology
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

open OldTest in
theorem old_test_jets (w : Window) :
    ∃ d : ℕ, ∀ᶠ a in table w, Numeric a → a.Valid → a.Cold → ∀ U j, (run a U).Spaced j →
    ∀ p : Period, a.radius j ≤ p.L → ∀ (z : Plane) (Y C M : Cloud),
    separated p a.η Y → (∀ y ∈ Y, y.1 ∈ p.domain) → C ⊆ Y → C ⊆ M →
    ∀ f ∈ labels a j C, ∀ F : Patch,
      let I := extend (patch (a.R j) true)
      (∀ i ∈ I, F i ∈ support p Y ∧ ‖F i-z‖ ≤ 40*K₀ a*a.R j) →
      (∀ i ∈ band a j, F i = liftAt p z (f i)) →
      ∀ X : Cloud, let r := run a U
        let Z := fun u => Run.move p (mobile M u) Y
        let ν := fun u => moved r j p z C f u
        RelativeCut X (a.R j) d (fun u =>
          regularity a j (shiftedPatch p M I F u) (motion (a.R j) (r.spacing j) p (ν u)) *
            detect a j (r.spacing j) p (ν u) (Z u)) := by
  obtain ⟨d,polar⟩ := polar_jets
  obtain ⟨e,fit⟩ := frob_jets (max 5 d+1)
  obtain ⟨k,trigger⟩ := trigger_jets w
  obtain ⟨m,window⟩ := detector_jets k
  obtain ⟨n,reg⟩ := regular_jets w (max 5 d+1+1)
  refine ⟨8+n+(8+e+m),?_⟩
  filter_upwards [scales w,trigger,reg,large_radius w (polar.and (fit.and window))]
    with a scale star regular rules
  intro num valid _ U j sp p hp z Y C M sep dom cy cm f lab F I near fixed X r Z ν
  let l := r.spacing j
  have h : Data a j l p z Y C M f F :=
    ⟨scale num valid U j sp,hp,sep,dom,cy,cm,lab,near,fixed⟩
  have two : (2:ℝ) ≤ a.R j := by linarith only [h.hr]
  let B := fun u => matrix (a.R j) p (channel a j p z C f u)
  let W := fun u => motion (a.R j) l p (channel a j p z C f u)
  let P := fun u => regularity a j (shiftedPatch p M I F u) (W u)
  let H := detectors a j l p z Y M (fun u => centre (a.R j) p (channel a j p z C f u))
  have eq : (fun u => detect a j l p (ν u) (Z u)) =ᶠ[𝓝 (id : Map)]
      (fun u => fitCap l (B u) * H u) := detect_eq h
  obtain ⟨branch,test,local'⟩ := rules num j
  obtain ⟨b₁,b₂⟩ := matrix_coord h X
  rcases branch X B l h.length b₁ b₂ with off|rot
  · refine (fixed_cut X h.one _ (y := 0) ⟨le_rfl,zero_le_one⟩).congr ?_
    filter_upwards [eq,off] with u he hz
    change 0 = P u * detect a j l p (ν u) (Z u)
    rw [he,hz,zero_mul,mul_zero]
  have turn : Rot X (a.R j) d (angleAt a j p z C f) := rot
  have reg' : RelativeCut X (a.R j) n P :=
    regular j l p z Y C M f F h X W (differences h turn)
  obtain ⟨g₁,g₂⟩ := gate_args h turn
  have mat : RelativeCut X (a.R j) e (fun u => fitCap l (B u)) :=
    (test X _ _ g₁ g₂ _ (fit_width h)).1
  have tr := star j l h.toScale p hp Y sep dom M
  have det : RelativeCut X (a.R j) m H :=
    local' a j l p z Y M rfl h.toScale hp sep dom tr X _ (centre_coord h X)
  exact reg'.mul two ((mat.mul two det).congr eq.symm)

end Orient.Swap.Jet
