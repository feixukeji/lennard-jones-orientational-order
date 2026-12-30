import Order.JetChoice

/-! A collar site and its first spoke determine either patch, including
the extra incidences beyond the tested sites. -/
noncomputable section
open LJ LJ.Local Set Filter
open scoped Classical
namespace Orient.Swap.Jet
open Concrete

variable {R : ℕ} {o : Bool}

private lemma traverse {x y : ℤ} {b : ℕ} (P : ℤ → Prop) (base : P x)
    (hx : 4*x.natAbs ≤ 25*b) (hy : 4*y.natAbs ≤ 25*b)
    (step : ∀ u v : ℤ, 4*u.natAbs ≤ 25*b → 4*v.natAbs ≤ 25*b →
      (v-u).natAbs = 1 → P u → P v) : P y := by
  rcases le_total x y with h|h
  · induction y, h using Int.leInduction with
    | base => exact base
    | succ y h ih => exact step y _ (by omega) hy (by omega) (ih (by omega))
  induction y, h using Int.leInductionDown with
  | base => exact base
  | pred y h ih => exact step y _ (by omega) hy (by omega) (ih (by omega))

lemma patch_paths (P : Lattice → Prop) (base : P (anchor R))
    (step : ∀ v ∈ patch R o, ∀ k, v+eu k ∈ patch R o → P v → P (v+eu k)) :
    ∀ v ∈ patch R o, P v := by
  cases o
  · exact patch_connected P base step
  have row {y : ℤ} (lo : 3*R ≤ 4*y.natAbs) (hi : 4*y.natAbs ≤ 25*R)
      {x z : ℤ} (hx : 4*x.natAbs ≤ 25*R) (hz : 4*z.natAbs ≤ 25*R) (a : P (x,y)) :
      P (z,y) := by
    refine traverse (fun w => P (w,y)) a hx hz ?_
    intro i j u v eq h
    have mem : (i,y) ∈ patch R true := in_patch (by unfold rad; omega) (by unfold rad; omega)
    rcases (show j = i+1 ∨ j = i-1 by omega) with rfl|rfl
    · simpa [eu] using step _ mem 0
        (in_patch (by simp [rad,eu]; omega) (by simp [rad,eu]; omega)) h
    simpa [eu,sub_eq_add_neg] using step _ mem 3
      (in_patch (by simp [rad,eu]; omega) (by simp [rad,eu]; omega)) h
  have col {x : ℤ} (lo : 3*R ≤ 4*x.natAbs) (hi : 4*x.natAbs ≤ 25*R)
      {y z : ℤ} (hy : 4*y.natAbs ≤ 25*R) (hz : 4*z.natAbs ≤ 25*R) (a : P (x,y)) :
      P (x,z) := by
    refine traverse (fun w => P (x,w)) a hy hz ?_
    intro i j u v eq h
    have mem : (x,i) ∈ patch R true := in_patch (by unfold rad; omega) (by unfold rad; omega)
    rcases (show j = i+1 ∨ j = i-1 by omega) with rfl|rfl
    · simpa [eu] using step _ mem 1
        (in_patch (by simp [rad,eu]; omega) (by simp [rad,eu]; omega)) h
    simpa [eu,sub_eq_add_neg] using step _ mem 4
      (in_patch (by simp [rad,eu]; omega) (by simp [rad,eu]; omega)) h
  let t : ℤ := (5*R:ℕ)
  have a : 3*R ≤ 4*t.natAbs := by unfold t; omega
  have b : 4*t.natAbs ≤ 25*R := by unfold t; omega
  have line {y : ℤ} (hy : 4*y.natAbs ≤ 25*R) : P (t,y) :=
    col a b (y := 0) (by simp) hy base
  rintro ⟨x,y⟩ mem
  have h : 3*R ≤ 4*max x.natAbs y.natAbs ∧ 4*max x.natAbs y.natAbs ≤ 25*R :=
    (Finset.mem_filter.mp mem).2
  by_cases lo : 3*R ≤ 4*y.natAbs
  · exact row lo (by omega) b (by omega) (line (by omega))
  exact col (by omega) (by omega) b (by omega) (row a b b (by omega) (line b))

lemma band_patch {a : Params} {j : ℕ} {v : Lattice} (o : Bool) (hv : v ∈ band a j) :
    v ∈ patch (a.R j) o := by
  obtain ⟨lo,hi⟩ := hv
  cases o
  · exact refill_patch.mpr hi
  exact in_patch (by omega) (by omega)

lemma broad_scale (w : Window) :
    ∀ᶠ a in table w, SpokeScale (wider (wider a)) := by
  apply table_iff.mpr
  refine .of_forall fun _ => ?_
  filter_upwards [self_mem_nhdsWithin] with η e
  have pos : 0 < η := e
  intro L _ Ct _ ct _
  let K := 30*(1+Gen.spacing w.m w.n)
  filter_upwards [knobs_large (by decide : 7 < 26) 200,
    knobs_large (by decide : 7 < 26) (12*K/η)] with x h k
  have p : 0 < x 7 := by linarith
  have lt := (div_lt_iff₀ pos).mp k
  refine .of_forall fun _ _ _ => ⟨show 2*(2*(x 7)⁻¹) ≤ 1/50 by field_simp; linarith,
    show 3*(2*(2*(x 7)⁻¹))*K ≤ η by field_simp; linarith⟩

variable {a : Params} {l : ℕ → ℝ} {j : ℕ} {p : Period} {F G : Patch}
  {ν μ : Channel} {A B : Cloud}

lemma live.faces (h : live a l j p ν A o F) (sc : SpokeScale (wider a))
    (ht : 0 < a.τ) (hl : l j ∈ Ioc (0:ℝ) (K₀ a)) :
    FacesGood (wider a) (K₀ a) (patch (a.R j) o) F := by
  have pos := h.2
  cases o
  · exact fun v hv i => star_step sc ht hl (by linarith : a.τ/10 < a.τ/8) (by linarith)
      (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul pos)) v hv) i
  exact fun v hv i => star_step sc ht hl (by linarith : a.τ/2 < a.τ) (by linarith)
    (Finset.prod_ne_zero_iff.mp (right_ne_zero_of_mul (left_ne_zero_of_mul pos)) v hv) i

def broad (a : Params) (j : ℕ) (p : Period) (ν : Channel) (A : Cloud)
    (o : Bool) (F : Patch) :=
  F ∈ completions a j p ν A o ∧
    FacesGood (wider (wider a)) (K₀ a) (patch (a.R j) o) F

lemma broad_unique (s : SpokeScale (wider (wider a))) (ht : 0 < a.τ) (hr : 0 < a.R j)
    (g : broad a j p ν A o F) (h : broad a j p μ B o G)
    (x : ν.2.1 ∪ A = μ.2.1 ∪ B) (z : ν.1 = μ.1)
    (e : address (a.R j) ν.2.2 = address (a.R j) μ.2.2) : F = G := by
  let V := patch (a.R j) o
  have sep : ∀ w ∈ extend V, F w ≠ G w → a.η ≤ ‖F w-G w‖ := by
    intro w hw ne
    obtain ⟨b,hb,eb,_⟩ := g.1.2.2.2.2.2.2.1 w hw
    obtain ⟨c,hc,ec,_⟩ := h.1.2.2.2.2.2.2.1 w hw
    rw [← x] at hc
    rw [← z] at ec
    have mem : (F w,b.2) ∈ up p ν.1 (ν.2.1 ∪ A) :=
      Finset.mem_image.mpr ⟨b,hb,Prod.ext eb rfl⟩
    have mem' : (G w,c.2) ∈ up p ν.1 (ν.2.1 ∪ A) :=
      Finset.mem_image.mpr ⟨c,hc,Prod.ext ec rfl⟩
    exact (up_sep g.1.1 ν.1 _ mem _ mem' (fun e => ne (congrArg Prod.fst e))).le
  have fix (w) (hw : w ∈ band a j) (eq : ν.2.2 w = μ.2.2 w) : F w = G w := by
    rw [g.1.2.2.2.2.2.1 _ hw,h.1.2.2.2.2.2.1 _ hw,z,eq]
  obtain ⟨ba,bb⟩ := anchor_band a j hr
  have b := fix _ ba (congrArg Prod.fst e)
  have b' := fix _ bb (congrArg Prod.snd e)
  have go := fun {v} (hv : v ∈ V) => spokes_eq s
    (by change 0 < 2*(2*a.τ); positivity) ⟨zero_lt_one.trans_le (K_large a),le_rfl⟩ g.2 h.2 sep hv
  let P := fun w => F w = G w ∧ ∀ k, F (w+eu k) = G (w+eu k)
  have all : ∀ w ∈ V, P w := by
    refine patch_paths P ⟨b,go (band_patch o ba) b (j := 1) b'⟩ ?_
    intro w _ k hw h'
    have rev : w+eu k+eu (k+3) = w := by fin_cases k <;> simp [eu,Prod.ext_iff]
    exact ⟨h'.2 k,go hw (h'.2 k) (j := k+3) (by rw [rev,h'.1])⟩
  funext w
  by_cases hw : w ∈ extend V
  · rcases Finset.mem_union.mp hw with m|m
    · exact (all _ m).1
    obtain ⟨⟨u,k⟩,hu,rfl⟩ := Finset.mem_image.mp m
    exact (all u (Finset.mem_product.mp hu).1).2 k
  exact (g.1.2.2.2.2.2.2.2.2.1 _ hw).trans (h.1.2.2.2.2.2.2.2.2.1 _ hw).symm

end Orient.Swap.Jet
