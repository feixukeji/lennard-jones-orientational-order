import Orient.Rec.Fibre.Interior
import Orient.Rec.Fibre.Transport

/-! Common deep walls on any further subdivision of a record. -/
noncomputable section
open LJ LJ.Local Set Filter MeasureTheory
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete Code

variable {p : Period} {b : Record} {x y : b.Space} {r : Run} {j k : ℕ} {X : Cloud}

lemma same_support (h : b.placed p x = X.image fun u => (u.1,∅)) :
    support p (b.placed p x) = support p X := by
  have e : points (X.image fun u => (u.1,(∅:Bits))) = points X := by
    apply Subtype.ext
    simp [points,Finset.coe_image,image_image]
  rw [h,support,e]; rfl

lemma deep_gate (v : r.a.Valid) (sp : r.Spaced j) (a : Interior r.a) (hx : r.admissible j p X)
    (hp : b.K = Finset.univ.image fun m => p.wrap (b.pin m))
    (sel : ∀ u ∈ X, ¬Good (r.spacing j) (r.a.tol j) (support p X) u.1 → u.1 ∈ b.K)
    (pl : b.placed p x = X.image fun u => (u.1,∅))
    (h : b.rel p r.a.ε b.lift x) (g : b.rel p r.a.ε b.lift y)
    {i : Fin b.free} (hd : deep r j p b y i k) :
    gateOn (support p X) (r.spacing (birth r.a k)) r.a.τ (p.wrap (x i)) (2^k) = 1 := by
  have hl := spacing_pos hx
  have d := frozen_spacing sp v.2.2.2.2.2.2.1 a.2.2.1 a.2.2.2.1 hl hd.1
  apply a.2.2.2.2 j (p.lift (points X)) _ _ (one_le_pow₀ (by decide)) _ _ d
  · change _ ∈ support p X
    rw [← same_support pl]
    apply wrap_mem_support
    rw [p.wrap_eq (p.wrap_spec _).1]
    exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  intro z hz l
  apply unwrapped_good hz
  obtain ⟨u,hu,eu⟩ := support_wrap (X := X) hz
  rw [← eu]
  by_contra bad
  have m := sel u hu bad
  rw [eu] at m
  have low := hd.2 _ m
  rw [hp] at m
  obtain ⟨n,_,e⟩ := Finset.mem_image.mp m
  have dist := Record.fibre_dist h g v.2.2.2.2.2.2.2.2.1.le
    (by linarith [a.2.1]) (.inl n) (.inr i)
  change sepDist p (b.pin n) (y i) ≤ 2*sepDist p (b.pin n) (x i) at dist
  rw [← p.sep_wrap (b.pin n) (x i),← p.sep_wrap (b.pin n) (y i),e,p.sep_symm (p.wrap z) (p.wrap (y i))] at dist
  rw [← p.sep_wrap (y i) (p.wrap z),p.wrap_eq (p.wrap_spec _).1] at low
  have t := p.sep_le_norm z (p.wrap (x i))
  rw [← p.sep_wrap z _,p.wrap_eq (p.wrap_spec _).1] at t
  push_cast at l
  linarith [mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right a.1
    (show (0:ℝ) < 2^k by positivity)) hl,show (0:ℝ) < 2^k*r.spacing j by positivity]

def Matches (r : Run) (B : Book) :=
  r.gate = gate r.a r.spacing ∧ r.contrasts = contrasts r.a r.spacing ∧
    ∀ j p b i k, B.tests j p b i k =
      let X := b.placed p b.lift
      let Y := chart (support p X) (r.spacing (birth r.a k)) r.a.τ (p.wrap (b.lift i)) (2^k)
      (tests (2^k)).map fun f x => Real.sqrt (2^k) * frob (f (moved p b x ∘ Y)) / r.a.b

variable {B : Book} {γ : ℝ}

lemma pin_failure (hx : r.admissible j p X) (sel : Selections r j p X b) :
    ∀ u ∈ X, ¬Good (r.spacing j) (r.a.tol j) (support p X) u.1 → u.1 ∈ b.K := by
  intro u hu bad
  apply sel.1 u hu bad u hu
  rw [p.sep_self]
  exact mul_nonneg (by positivity) (spacing_pos hx).le

theorem deep_walls (v : r.a.Valid) (sp : r.Spaced j) (a : Interior r.a) (M : Matches r B)
    (disc : ∀ Z, r.admissible j p Z → Discrete r j B γ p Z (B.encode γ j p Z))
    (hx : r.admissible j p X) (d : Discrete r j B γ p X b)
    (rel : ∀ x ∈ B.piece r γ j p b, b.rel p r.a.ε b.lift x)
    (g : b.rel p r.a.ε b.lift y) : DeepWalls B r γ j p b y := by
  intro i k hd Z hz z ez
  have h := rel z ⟨Z,hz,ez⟩
  have f := disc Z hz
  rw [ez] at f
  have sel := f.sel
  have equ : b.placed p z = Z.image fun u => (u.1,∅) := f.placed
  have gateZ := deep_gate v sp a hz d.pins (pin_failure hz sel) equ h g hd
  have e₀ := v.2.2.2.2.2.2.2.2.1.le
  have idrel : b.rel p r.a.ε b.lift b.lift := by
    intro i j w; simp only [sub_self,norm_zero]; exact mul_nonneg e₀ (norm_nonneg _)
  have gateX := deep_gate v sp a hx d.pins (pin_failure hx d.sel) d.placed idrel g hd
  have t := frozen_spacing sp v.2.2.2.2.2.2.1 a.2.2.1 a.2.2.2.1 (spacing_pos hx) hd.1
  have zero := deep_zero (b := b) hz sel d.pins h g e₀ (by linarith [a.2.1]) (by linarith [a.1]) hd
  refine ⟨by rw [M.1]; exact gateZ,zero,?_⟩
  have ct : (b.placed p b.lift).card = b.fixed+b.free := by
    rw [d.placed,d.card]
    exact Finset.card_image_of_injOn fun _ ha _ hc e =>
      fst_inj v.2.2.1 hx.2.2.2.2 ha hc (Prod.mk.inj e).1
  rw [← same_support d.placed] at gateX
  rw [← same_support equ] at gateZ
  have u := moved_tests t.positive t.tau t.small ct h a.2.1 i
    (by rw [gateX]; exact zero_lt_one)
    (by rw [gateZ]; exact zero_lt_one)
  rw [M.2.2,Run.args,M.2.1,contrasts,← same_support equ]
  simpa only [List.map_map,Function.comp_def] using u.map (fun t => Real.sqrt (2^k)*t/r.a.b)

theorem walls_uniform (charts : Charts) : Uniform D fun r B => ∀ j, r.Spaced j →
    ∀ γ p X, r.admissible j p X →
    let b := B.encode γ j p X
    (∀ x ∈ B.piece r γ j p b, b.rel p r.a.ε b.lift x) →
    ∀ Q, OnPiece B r γ j p b Q → DeepWalls B r γ j p b (∫ x, x ∂Q) := by
  intro w
  filter_upwards [discrete w,interior charts w] with a disc u
  intro ha hv hc U hu j sp γ p X hx b h Q hQ
  have ins := disc ha hv hc U hu j sp γ p
  have : IsProbabilityMeasure Q := hQ.1
  exact deep_walls hv sp u ⟨rfl,rfl,fun _ _ _ _ _ => rfl⟩ ins hx (ins X hx) h
    (Record.rel_mean hQ.2.1 (hQ.2.2.mono h))

end Orient.Rec.Fibre
