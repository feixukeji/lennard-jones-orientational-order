import SunHu.FarTail
open LJ LJ.Local LJ.Low LJ.LowStatement SunHu.Cutoff SunHu.Spec
open MeasureTheory Filter Real Topology Finset
open scoped Classical
noncomputable section
namespace SunHu.Period

def ImageBound (p : Powers) (C : ℝ) :=
  ∀ R : ℝ, 20 ≤ R → ∀ v : Plane, ‖v‖ ≤ 19*R/20 → |imageV p R v| ≤ C/R^6

variable {p : Powers} {c : Cell} {C : ℝ} {D U : Window} {Y : Config} {k : ℕ}

theorem pairs_bound (g : ImageBound p C) (r : 20 ≤ c.R) {A B : Finset Plane}
    (a : ∀ x ∈ A, 20*‖x‖ ≤ c.R) (b : ∀ y ∈ B, y ∈ c.W.carrier) :
    |pairs p c.R A B| ≤ A.card*(B.card*(C/c.R^6)) := by
  have t (x) (m : x ∈ A) (y) (l : y ∈ B) :
      |imageV p c.R (x-y)| ≤ C/c.R^6 :=
    g _ r _ ((norm_sub_le x y).trans (by linarith [a x m,c.outside y (b _ l)]))
  apply (abs_sum_le_sum_abs _ _).trans
  apply le_trans (b:=∑ _x ∈ A, (B.card:ℝ)*(C/c.R^6))
  · apply sum_le_sum
    intro x h
    apply (abs_sum_le_sum_abs _ _).trans
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (t x h)
  · simp

theorem image_cost (g : ImageBound p C) (cp : 0 < C) (r : 20 ≤ c.R)
    (d : Division c.W U D) (sub : Y.1 ⊆ U.carrier)
    {x : Fin k → Plane} (inj : Function.Injective x)
    (inside : ∀ i, x i ∈ D.carrier) (a : ∀ i, 20*‖x i‖ ≤ c.R) :
    |change p c.R U Y x| ≤ (8*load Y + 1)*C/c.R^3*k^2 := by
  have rp : 1 ≤ c.R := by linarith
  have rt := zero_lt_one.trans_le rp
  have y : U.carrier ⊆ c.W.carrier := d.union.symm ▸ Set.subset_union_left
  have e (z) (h : z ∈ im x) : 20*‖z‖ ≤ c.R := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h;exact a i
  have b (z) (h : z ∈ im x) : z ∈ c.W.carrier := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp h;rw [d.union]; exact Or.inr (inside i)
  have f := pairs_bound (c:=c) g r e (B:=U.points Y)
    (fun _ t => y ((Window.mem_points _ _ _).mp t).2)
  have l := pairs_bound (c:=c) g r e b
  rw [card_im inj,Fintype.card_fin] at f l
  have j : (k:ℝ) ≤ k^2 := by exact_mod_cast (Nat.le_self_pow (by decide) k)
  have n := load_pos Y
  have p₁ : ↑k * (((U.points Y).card:ℝ) * (C/c.R^6)) ≤
      8*load Y*C/c.R^3*k^2 := by
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (size_bound r y sub)
      (by positivity : 0 ≤ C/c.R^6)) (Nat.cast_nonneg (α:=ℝ) k)).trans
    apply le_trans _ (mul_le_mul_of_nonneg_left j
      (by positivity : 0 ≤ 8*load Y*C/c.R^3))
    exact le_of_eq (by field_simp;ring)
  have p₂ : (k:ℝ)*(k*(C/c.R^6)) ≤ C/c.R^3*k^2 := by
    have v := div_le_div_of_nonneg_left cp.le (pow_pos rt 3)
      (pow_le_pow_right₀ rp (by decide : (3:ℕ) ≤ 6))
    linarith [mul_le_mul_of_nonneg_right v (sq_nonneg (k:ℝ))]
  unfold change
  apply (abs_add_le _ _).trans
  rw [abs_div,abs_of_pos (zero_lt_two : (0:ℝ)<2)]
  rw [add_mul,one_mul,add_div]
  linarith [f.trans p₁,l.trans p₂,abs_nonneg (pairs p c.R (im x) (im x))]




theorem exponent_gap {β M μ : ℝ} (hb : 0 < β) (g : ImageBound p C) (cp : 0 < C)
    {H : ℕ} (h : 20 ≤ (H:ℝ)) (r : (H:ℝ) ≤ c.R)
    (d : Division c.W U D) (sub : Y.1 ⊆ U.carrier)
    (small : load Y ≤ M) {x : Fin k → Plane} (inj : Function.Injective x)
    (inside : ∀ i, x i ∈ D.carrier) (a : ∀ i, 20*‖x i‖ ≤ H) :
    |exponent p c.R β μ U Y x - std p β μ (trim Y H) x| ≤
      β * (tailK p*M + (8*M+1)*C)/H^3 * k^2 := by
  have f := image_cost g cp (h.trans r) d sub inj inside (fun i => (a i).trans r)
  have z : Good Y := good_finite ((Y.2 U.bound).subset fun _ e =>
    ⟨e,U.bounded (sub e)⟩)
  have e := outer_trim (p:=p) z (H:=H) (x:=x) (fun i => by linarith [a i])
  have hp : 0 < (H:ℝ) := by linarith
  have j : (k:ℝ) ≤ k^2 := by exact_mod_cast (Nat.le_self_pow (by decide) k)
  have ht := tailK_pos p
  have l := load_pos Y
  have m := l.trans small
  have b₁ : (k:ℝ) * (tailK p/H^3*load Y) ≤ tailK p*M/H^3*k^2 := by
    rw [mul_comm (k:ℝ),div_mul_eq_mul_div]
    gcongr
  have b₂ : (8*load Y+1)*C/c.R^3*k^2 ≤ (8*M+1)*C/H^3*k^2 := by gcongr
  have v := abs_le.mp (e.trans b₁)
  have w := abs_le.mp (f.trans b₂)
  have s : β * (tailK p*M + (8*M+1)*C)/H^3 * k^2 =
      β*(tailK p*M/H^3*k^2 + (8*M+1)*C/H^3*k^2) := by ring
  rw [s,exponent,std,std,abs_le]
  constructor <;> linarith [mul_le_mul_of_nonneg_left v.1 hb.le,
    mul_le_mul_of_nonneg_left v.2 hb.le,mul_le_mul_of_nonneg_left w.1 hb.le,
    mul_le_mul_of_nonneg_left w.2 hb.le]


theorem gaussian (p : Powers) {z : Plane} {L β : ℝ} (hl : 0 < L) (hb : 0 < β) (M μ : ℝ) :
    ∃ B : ℝ, ∀ Y : Config, Good Y → load Y ≤ M → ∀ H : ℕ, ∀ k : ℕ,
      ∀ x : Fin k → Plane, Function.Injective x → (∀ i, x i ∈ Local.square z L) →
        std p β μ (trim Y H) x + 2*(k:ℝ)^2 ≤ B := by
  obtain ⟨B,_,b⟩ := stable p z hl (u:=3/β) (by positivity)
  obtain ⟨A,w⟩ := field_threshold p (R:=2*L+‖z‖) (by positivity) M
  refine ⟨(β*(B+A+μ))^2,?_⟩
  intro Y h m H k x inj inside
  obtain ⟨s,t⟩ := good_decay p h
  have e (i : Fin k) (_ : i ∈ univ) :
      -A ≤ ∑' y : (trim Y H).1, Gen.V p.m p.n (dist (x i) y.val) := by
    simp only [dist_eq_norm]
    apply w Y s (t.trans m) (trim Y H) (fun _ e => e.1)
    exact (norm_le_norm_sub_add _ _).trans (add_le_add_left
      (mem_closedBall_iff_norm.mp (square_subset_ball z L (inside i))) _)
  have v : k*(-A) ≤ outerV p.m p.n x (trim Y H) := by
    simpa only [outerV,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      using Finset.sum_le_sum e
  have u := mul_le_mul_of_nonneg_left (b k x inj inside) hb.le
  rw [mul_sub,←mul_assoc,mul_div_cancel₀ _ hb.ne'] at u
  unfold std
  linarith [mul_le_mul_of_nonneg_left v hb.le,
    sq_nonneg (β*(B+A+μ)-k),sq_nonneg (β*(B+A+μ)),sq_nonneg (k:ℝ)]

end SunHu.Period

