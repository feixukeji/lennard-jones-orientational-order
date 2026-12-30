import Orient.Rec.Fibre.Hex

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre
open Concrete

variable {ℓ τ : ℝ} {x : Plane} {f g : Fin 6 → Plane}

structure Spokes (ℓ : ℝ) (x : Plane) (f : Fin 6 → Plane) (δ : ℝ) : Prop where
  length : ∀ i, |‖f i-x‖-ℓ| ≤ δ*ℓ
  step : ∀ i, ‖(f (i+1)-x)-rot6 (f i-x)‖ ≤ δ*ℓ

lemma err_sq (h : 0 < ℓ) {v : Plane} (hv : err ℓ v ≤ τ) :
    |‖v‖^2 - ℓ^2| ≤ τ * ℓ^2 := by
  rw [← div_le_iff₀ (by positivity),← abs_of_pos (by positivity : 0 < ℓ^2),← abs_div]
  rw [abs_of_pos (by positivity : 0 < ℓ^2),sub_div,div_self (by positivity)]
  exact hv

lemma err_len (h : 0 < ℓ) {v : Plane} (hv : err ℓ v ≤ τ) :
    |‖v‖-ℓ| ≤ τ*ℓ := by
  have t := Rigid.length_err (div_nonneg (norm_nonneg v) h.le)
    (show |(‖v‖/ℓ)^2-1| ≤ τ by rw [div_pow]; exact hv)
  rw [← div_le_iff₀ h,← abs_of_pos h,← abs_div,abs_of_pos h,sub_div,div_self h.ne']
  exact t

lemma spokes_of_err (hl : 0 < ℓ) (ht : 0 ≤ τ) (hs : τ ≤ 1/500)
    (e : ∀ i, err ℓ (f i-x) ≤ τ ∧ err ℓ (f (i+1)-f i) ≤ τ ∧
      0 < Local.cross (f i-x) (f (i+1)-x)) :
    Spokes ℓ x f 0.003 := by
  constructor
  · intro i
    exact (err_len hl (e i).1).trans (mul_le_mul_of_nonneg_right (by linarith) hl.le)
  intro i
  apply (hex_step hl ht (by linarith) (err_sq hl (e i).1) (err_sq hl (e (i+1)).1)
    (by rw [sub_sub_sub_cancel_right]; exact err_sq hl (e i).2.1) (e i).2.2).trans
  exact mul_le_mul_of_nonneg_right (by linarith) hl.le

lemma Spokes.weaken (hf : Spokes ℓ x f 0.003) (hl : 0 < ℓ) : Spokes ℓ x f 0.01 :=
  ⟨fun i => (hf.length i).trans (by linarith),fun i => (hf.step i).trans (by linarith)⟩

lemma Spokes.approx (hf : Spokes ℓ x f 0.01) (hl : 0 < ℓ) (i : Fin 6) (a : ℝ)
    (h : dist (rotP a (ℓ⁻¹ • (f i-x))) (Rigid.T (eu 0)) ≤ 0.01) (k : Fin 6) :
    dist (rotP a (ℓ⁻¹ • (f (i+k)-x))) (Rigid.T (eu k)) ≤ 0.06 := by
  let d (m : Fin 6) := dist (rotP a (ℓ⁻¹ • (f (i+m)-x))) (Rigid.T (eu m))
  have st (m : Fin 6) : d (m+1) ≤ d m + 0.01 := by
    unfold d
    rw [← add_assoc,Rigid.unit_next]
    refine (dist_triangle _ (rot6 (rotP a (ℓ⁻¹ • (f (i+m)-x)))) _).trans ?_
    rw [rot6.isometry.dist_eq,← rotP_rot6,(rotP a).isometry.dist_eq,map_smul,dist_eq_norm,
      ← smul_sub,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,add_comm]
    exact add_le_add le_rfl ((inv_mul_le_iff₀ hl).mpr (by rw [mul_comm]; exact hf.step _))
  have h0 : d 0 ≤ 0.01 := by simpa [d] using h
  have h1 : d 1 ≤ d 0 + 0.01 := st 0
  have h2 : d 2 ≤ d 1 + 0.01 := st 1
  have h3 : d 3 ≤ d 2 + 0.01 := st 2
  have h4 : d 4 ≤ d 3 + 0.01 := st 3
  have h5 : d 5 ≤ d 4 + 0.01 := st 4
  change d k ≤ _
  fin_cases k <;> norm_num <;> linarith

theorem Spokes.agree (hf : Spokes ℓ x f 0.01) (hg : Spokes ℓ x g 0.01) (hl : 0 < ℓ)
    (sub : ∀ k, ∃ l, g l = f k) (i : Fin 6) (hi : f i = g i) : ∀ k, f k = g k := by
  obtain ⟨a,e⟩ := Rigid.turn_to (ℓ⁻¹ • (f i-x)) (Rigid.T (eu 0))
  have h : dist (rotP a (ℓ⁻¹ • (f i-x))) (Rigid.T (eu 0)) ≤ 0.01 := by
    rw [e,Rigid.unit_norm,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hl).le,← div_eq_inv_mul,
      ← div_self hl.ne',← sub_div,abs_div,abs_of_pos hl,div_le_iff₀ hl]
    exact hf.length i
  intro k
  obtain ⟨l,el⟩ := sub k
  have a₁ := hf.approx hl i a h (k-i)
  rw [hi] at h
  have a₂ := hg.approx hl i a h (l-i)
  rw [add_sub_cancel] at a₁
  rw [add_sub_cancel,el] at a₂
  have t : k-i = l-i := eu_inj (Rigid.lattice_sep
    ((dist_triangle_left _ _ _).trans_lt (lt_of_le_of_lt (add_le_add a₁ a₂) (by norm_num))))
  exact el.symm.trans (congrArg _ (sub_left_inj.mp t).symm)

def fan (X : Patch) (v : Lattice) (i : Fin 6) := X (v+eu i)

structure Frame (S : Set Plane) (ℓ : ℝ) (s : ℕ) (X : Patch) : Prop where
  mem : ∀ v ∈ ball (4*s+1), X v ∈ S
  spokes : ∀ v ∈ ball (4*s), Spokes ℓ (X v) (fan X v) 0.003
  full : ∀ v ∈ ball (4*s), ∀ z ∈ S, z ≠ X v → ‖z-X v‖ ≤ 1.2*ℓ → ∃ i, fan X v i = z

variable {S : Set Plane} {s : ℕ} {X Y : Patch}

lemma Frame.rotate (h : Frame S ℓ s X) (a : Fin 6) :
    Frame S ℓ s (X ∘ turn a false) := by
  have eq (v i) : fan (X ∘ turn a false) v i = fan X (turn a false v) (a+i) := by
    simp only [fan,Function.comp_apply,turn_add,turn_eu]
  refine ⟨fun _ hv => h.mem _ ((turn_mem _ _).mpr hv),fun v hv => ?_,fun v hv z hz ne d => ?_⟩
  · have t := h.spokes _ ((turn_mem a false).mpr hv)
    constructor
    · intro i; rw [eq]; exact t.length _
    intro i
    rw [eq,eq,← add_assoc]
    exact t.step _
  obtain ⟨i,e⟩ := h.full _ ((turn_mem a false).mpr hv) z hz ne d
  exact ⟨i-a,by rw [eq,add_sub_cancel,e]⟩

lemma Frame.continue_of (h : Frame S ℓ s Y) (hl : 0 < ℓ)
    (mem : ∀ v ∈ ball (4*s+1), X v ∈ S)
    (sp : ∀ v ∈ ball (4*s), Spokes ℓ (X v) (fan X v) 0.01)
    (e : X 0 = Y 0) (t : X (1,0) = Y (1,0)) :
    ∀ v ∈ ball (4*s+1), X v = Y v := by
  apply propagate e t
  intro v hv eq
  have a := sp v hv
  rw [eq] at a
  apply a.agree ((h.spokes _ hv).weaken hl) hl
  intro k
  have w := abs_le.mp (a.length k)
  unfold fan at w
  apply h.full _ hv _ (mem _ (step_mem hv k))
  · intro bad
    rw [bad,sub_self,norm_zero] at w
    linarith
  linarith

lemma Frame.agree (h : Frame S ℓ s X) (g : Frame S ℓ s Y) (hl : 0 < ℓ)
    (e : X 0 = Y 0) (t : X (1,0) = Y (1,0)) :
    ∀ v ∈ ball (4*s+1), X v = Y v :=
  g.continue_of hl h.mem (fun _ hv => (h.spokes _ hv).weaken hl) e t

end Orient.Rec.Fibre
