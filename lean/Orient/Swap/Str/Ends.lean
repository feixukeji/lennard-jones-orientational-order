import Orient.Swap.Str.Price

/-! Cancel the two end terms on paired samples. No measurability of
the functions in the additive decomposition is needed. -/
noncomputable section
open Set Filter MeasureTheory Orient.Concrete
open scoped Classical
namespace Orient.Swap.Str

def common (R : ℕ) := Run.mask (fun n => R ≤ n ∧ n < 5*R)
def insideEnd (R : ℕ) := Run.mask (· < 2*R)
def outsideEnd (R : ℕ) := Run.mask (fun n => 9*R ≤ 2*n)

def barriers (r : Run) (j : ℕ) (p : Period) (ν : Channel) (x : Patch) :=
  ((r.middle j p ν (common (r.a.R j) x)).map (fun z => (wall z).toReal)).sum

def SplitWith (r : Run) (j : ℕ) (p q : Period) (ν : Channel) (G : Patch → ℝ) :=
  ∃ (L : Bool → Cloud → Patch → ℝ) (B : Bool → Patch → ℝ),
    ∀ e ∈ r.seams j p ν,
      |(-r.logWeight j p q ν e) - (G (common (r.a.R j) e.field) + barriers r j p ν e.field +
        L e.oldCore e.core (insideEnd (r.a.R j) e.field) +
        B e.periodic (outsideEnd (r.a.R j) e.field))| ≤ r.a.margin j

variable {r : Run} {j n R k : ℕ} {p q : Period} {ν : Channel} {G : Patch → ℝ}
  {both : Bool} {x y a b : Seam}

theorem split_with (h : r.Split j p q ν) : ∃ G, SplitWith r j p q ν G := by
  obtain ⟨_,G,L,B,e⟩ := h
  exact ⟨G,L,B,fun v hv => (e v hv).2.2.2.2⟩

structure Crossed (r : Run) (j : ℕ) (p : Period) (ν : Channel) (k : ℕ) (both : Bool)
    (x y a b : Seam) : Prop where
  hx : x ∈ r.seams j p ν
  hy : y ∈ r.seams j p ν
  ha : a ∈ r.seams j p ν
  hb : b ∈ r.seams j p ν
  ext₁ : a.periodic = x.periodic
  ext₂ : b.periodic = y.periodic
  int₁ : a.oldCore = (if both then x else y).oldCore ∧ a.core = (if both then x else y).core
  int₂ : b.oldCore = (if both then y else x).oldCore ∧ b.core = (if both then y else x).core
  field₁ : a.field = exchange (r.a.R j) k both x.field y.field
  field₂ : b.field = exchange (r.a.R j) k both y.field x.field

def change (K : Patch → ℝ) (x y a b : Seam) :=
  K a.field + K b.field - (K x.field + K y.field)

lemma end_cancel (hw : 0 < width (r.a.R j) (n+1)) (h : SplitWith r j p q ν G)
    (swap : Crossed r j p ν (n+1) both x y a b) :
    r.logWeight j p q ν x + r.logWeight j p q ν y -
        (r.logWeight j p q ν a + r.logWeight j p q ν b) ≤
    change (G ∘ common (r.a.R j)) x y a b + change (barriers r j p ν) x y a b +
      4*r.a.margin j := by
  obtain ⟨L,B,e⟩ := h
  have ea := (abs_le.mp (e a swap.ha)).2
  have eb := (abs_le.mp (e b swap.hb)).2
  have ex := (abs_le.mp (e x swap.hx)).1
  have ey := (abs_le.mp (e y swap.hy)).1
  have ai : insideEnd (r.a.R j) a.field =
      insideEnd (r.a.R j) (if both then x else y).field := by
    rw [swap.field₁,insideEnd,exchange_inside _ _ hw]
    cases both <;> rfl
  have bi : insideEnd (r.a.R j) b.field =
      insideEnd (r.a.R j) (if both then y else x).field := by
    rw [swap.field₂,insideEnd,exchange_inside _ _ hw]
    cases both <;> rfl
  have ao : outsideEnd (r.a.R j) a.field = outsideEnd (r.a.R j) x.field := by
    rw [swap.field₁]; exact exchange_outside ..
  have bo : outsideEnd (r.a.R j) b.field = outsideEnd (r.a.R j) y.field := by
    rw [swap.field₂]; exact exchange_outside ..
  rw [ai,ao,swap.int₁.1,swap.int₁.2,swap.ext₁] at ea
  rw [bi,bo,swap.int₂.1,swap.int₂.2,swap.ext₂] at eb
  simp only [change,Function.comp_apply]
  cases both <;> simp only [Bool.false_eq_true,↓reduceIte] at ea eb <;>
    linarith only [ea,eb,ex,ey]

/-- Recognize the energy estimates before passing to expectations.
`C` multiplies the smooth point cost and `D` the weighted wall cost. -/
theorem pair_cost (F : Coordinates r.a j (n+1) both)
    (h : SplitWith r j p q ν G) (swap : Crossed r j p ν (n+1) both x y a b)
    (W : Lattice → ℝ) {A C D t u : ℝ} (ha : 0 ≤ A) (hc : 0 ≤ C) (hd : 0 ≤ D)
    (moment : 16*(∑ v ∈ strips (r.a.R j) (n+1) both, W v^4) ≤
      (mesh r.a (r.a.R j) (n+1):ℝ)^2*A^4)
    (smooth : change (G ∘ common (r.a.R j)) x y a b ≤
      C*mass₂ (strips (r.a.R j) (n+1) both) (x.field-y.field) + t)
    (walls : change (barriers r j p ν) x y a b ≤
      D*(∑ v ∈ strips (r.a.R j) (n+1) both, W v*chi (coord (r.a.R j) (n+1) both v)*
        ‖x.field v-y.field v‖^2)+u) :
    r.logWeight j p q ν x + r.logWeight j p q ν y -
        (r.logWeight j p q ν a + r.logWeight j p q ν b) ≤
      (C+D*A)*‖F.white.project x.field-F.white.project y.field‖^2 + (t+u+4*r.a.margin j) := by
  have hw := F.mesh_pos.trans_le (mesh_le ..)
  linarith only [end_cancel hw h swap,smooth,walls,
    mul_le_mul_of_nonneg_left (F.lip x.field y.field) hc,
    mul_le_mul_of_nonneg_left (F.wall x.field y.field W ha moment) hd]

end Orient.Swap.Str
