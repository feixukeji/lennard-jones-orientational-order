import Orient.Rec.Fibre.Averages

noncomputable section
open LJ LJ.Local Set
open scoped Classical
namespace Orient.Rec.Fibre.Mesh
open Concrete

def mapCols (ℓ : ℝ) (b : Bool) : (Plane × Plane) →ₗ[ℝ] Plane × Plane where
  toFun G := (scaled ℓ b G.1,scaled ℓ b G.2)
  map_add' := by intros; simp [scaled,smul_add]
  map_smul' := by
    intro r G
    simp only [scaled,Prod.smul_fst,Prod.smul_snd,map_smul,RingHom.id_apply,Prod.smul_mk]
    exact Prod.ext (smul_comm _ _ _) (smul_comm _ _ _)

lemma map_columns (ℓ : ℝ) (b : Bool) (x y) :
    mapCols ℓ b (columns x y) = columns (scaled ℓ b x) (scaled ℓ b y) := by
  apply Prod.ext
  · rfl
  simp [mapCols,columns,scaled,smul_sub]
  module

lemma scaled_add (ℓ : ℝ) (b : Bool) (x y : Plane) :
    scaled ℓ b x + scaled ℓ b y = scaled ℓ b (x+y) := by simp [scaled,smul_add]

lemma grad_map (P : Patch) (ℓ : ℝ) (a : Fin 6) (b : Bool) (s : ℕ) (v : Lattice) :
    mapCols ℓ b (grad (P ∘ turn a b) s v) = grad (sample P ℓ a b) s v := by
  simp only [grad,map_smul,map_sum,Concrete.cell,map_columns,sample,Function.comp_apply,
    scaled_sub,scaled_add]

lemma frob_map {ℓ : ℝ} (hl : 0 < ℓ) (b : Bool) (G : Plane × Plane) :
    frob G ^ 2 = ℓ^2*frob (mapCols ℓ b G)^2 := by
  rw [frob,frob,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  change _ = ℓ^2*(‖scaled ℓ b G.1‖^2+‖scaled ℓ b G.2‖^2)
  rw [scaled_norm hl,scaled_norm hl]
  field_simp

def across (Y : Patch) :=
  let A := Y (1,0)-Y 0
  let B := Y (0,1)-Y 0
  let C := Y (-1,1)-Y 0
  columns A B - columns (B-C) B

lemma across_map (P : Patch) (ℓ : ℝ) (a : Fin 6) (b : Bool) :
    mapCols ℓ b (across (P ∘ turn a b)) = across (sample P ℓ a b) := by
  simp only [across,map_sub,map_columns,sample,Function.comp_apply,scaled_sub]

lemma across_bound {P : Patch} {ℓ E : ℝ} (a : Fin 6) (b : Bool) (hl : 0 < ℓ)
    (h : Measured ℓ 1 P E) : frob (across (sample P ℓ a b))^2 ≤ 32*E := by
  obtain ⟨e,t,c⟩ := h
  have d : Defect P ℓ (turn a b 0) (e 0) := by rw [turn_zero]; exact t _ (zero_mem _)
  have u : e 0 ^ 2 ≤ E := (Finset.single_le_sum (f := fun v => e v ^ 2)
    (fun _ _ => sq_nonneg _) (zero_mem _)).trans c
  let Y := sample P ℓ a b
  let A := Y (1,0)-Y 0
  let B := Y (0,1)-Y 0
  let D := Y (-1,1)-Y 0
  have z (i) : spoke Y 0 i = Y (eu i)-Y 0 := by rw [spoke,zero_add]
  have s := (sample_metric hl d 0).2
  have w := (sample_metric hl d 1).2
  rw [z,z] at s w
  change ‖B-rot6 A‖ ≤ 2*e 0 at s
  change ‖D-rot6 B‖ ≤ 2*e 0 at w
  have m : ‖A-(B-D)‖ ≤ 4*e 0 := by
    rw [show A-(B-D) = D-rot6 B + rot6 (rot6 (B-rot6 A)) by
      rw [map_sub rot6 B (rot6 A),map_sub rot6 (rot6 B) (rot6 (rot6 A)),rot6_pow3,rot6_rot6]; abel]
    apply (norm_add_le _ _).trans
    rw [LinearIsometryEquiv.norm_map,LinearIsometryEquiv.norm_map]
    linarith
  let H := A-(B-D)
  have eq : across Y = (H, (Real.sqrt 3)⁻¹ • (-H)) := by
    change columns A B-columns (B-D) B = _
    simp only [columns,H,Prod.mk_sub_mk]
    congr 1
    module
  change frob (across Y)^2 ≤ _
  rw [eq,frob,Real.sq_sqrt (by positivity)]
  simp only [norm_smul,norm_neg,Real.norm_of_nonneg (by positivity : 0 ≤ (Real.sqrt 3)⁻¹)]
  have l : (Real.sqrt 3)⁻¹*‖H‖ ≤ ‖H‖ := mul_le_of_le_one_left (norm_nonneg _)
    (inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by norm_num)))
  have n : ‖H‖^2 ≤ (4*e 0)^2 := pow_le_pow_left₀ (norm_nonneg _) m 2
  linarith [pow_le_pow_left₀ (by positivity) l 2]

def chargeFactor (C : ℝ) := 2304*C+32

theorem test_bound {C : ℝ} (hp : 0 < C) (rig : DiscreteRigidity C)
    {P : Patch} {ℓ E : ℝ} {s : ℕ} (hs : 0 < s) (hl : 0 < ℓ)
    (h : Measured ℓ s P E) {f} (m : f ∈ tests s) :
    (s:ℝ)^2*frob (f P)^2 ≤ chargeFactor C*ℓ^2*E := by
  have ep : 0 ≤ E := by obtain ⟨e,_,t⟩ := h; exact (Finset.sum_nonneg fun _ _ => sq_nonneg _).trans t
  change f ∈ (List.finRange 6).flatMap (row s) at m
  obtain ⟨a,_,t₁⟩ := List.mem_flatMap.mp m
  obtain ⟨b,_,t₂⟩ := List.mem_flatMap.mp t₁
  rcases List.mem_append.mp t₂ with t|t
  · obtain ⟨d,hd,rfl⟩ := List.mem_map.mp t
    let Y := sample P ℓ a b
    obtain ⟨θ,u⟩ := rig (2*s) (by positivity) (window Y (parent s d))
    have g := (grad_diff Y hs hd (Rigid.Q θ)).trans
      (mul_le_mul_of_nonneg_left (u.trans (mul_le_mul_of_nonneg_left (parent_strain a b hl hd h)
        hp.le)) (by norm_num))
    dsimp only
    rw [frob_map hl b,map_sub,grad_map,grad_map]
    change (s:ℝ)^2*(ℓ^2*frob (grad Y s 0-grad Y (2*s) (parent s d))^2) ≤ _
    unfold chargeFactor
    linarith [mul_le_mul_of_nonneg_left g (sq_nonneg ℓ),mul_nonneg (sq_nonneg ℓ) ep]
  split at t
  next e =>
    subst s
    obtain rfl := List.mem_singleton.mp t
    change ((1:ℕ):ℝ)^2*frob (across (P ∘ turn a b))^2 ≤ _
    rw [frob_map hl b,across_map,Nat.cast_one,one_pow,one_mul]
    unfold chargeFactor
    linarith [mul_le_mul_of_nonneg_left (across_bound a b hl h) (sq_nonneg ℓ),
      show 0 ≤ C*ℓ^2*E by positivity]
  simp at t

end Orient.Rec.Fibre.Mesh
