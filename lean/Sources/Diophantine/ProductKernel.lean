import DotsSampleImage

/-! CP190. Product-kernel calculations. The kernel is defined
termwise, not merely as the kernel of the limiting action. -/
noncomputable section
namespace DotsCurve.TateImage
open Filter Topology

variable {I G B : Type*} [Group G] [CommMonoid B]

def each {C : Type*} [Monoid C] (f : G →* C) : (I → G) →* (I → C) where
  toFun g := fun i => f (g i)
  map_one' := by ext; exact map_one f
  map_mul' x y := by ext; exact map_mul f _ _

def flip (I : Type*) (σ : G ≃* G) : (I → G) ≃* (I → G) :=
  MulEquiv.piCongrRight (fun _ => σ)

theorem flip_app (σ : G ≃* G) (x : I → G) (i : I) : flip I σ x i = σ (x i) := rfl

theorem flip_involutive (I : Type*) {σ : G ≃* G} (h : Function.Involutive σ) :
    Function.Involutive (flip I σ) := fun x => funext fun i => h (x i)

def joint (I : Type*) (ρ : G →* T) (χ : G →* B) : Subgroup (I → G) :=
  (each (I:=I) (ρ.prod χ)).ker

variable {ρ : G →* T} {χ : G →* B} {x : I → G}

theorem joint_iff : x ∈ joint I ρ χ ↔ ∀ i, ρ (x i)=1 ∧ χ (x i)=1 := by
  rw [joint,MonoidHom.mem_ker,funext_iff]
  exact forall_congr' fun i => ⟨fun h => ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩,
    fun h => Prod.ext h.1 h.2⟩

theorem comm_joint (hx : ∀ i, ρ (x i)=1) (y : I → G) :
    word x y ∈ joint I ρ χ := by
  apply joint_iff.mpr
  intro i
  refine ⟨?_,comm_trivial χ (word_mem (x i) (y i))⟩
  change ρ (x i*y i*(y i*x i)⁻¹)=1
  have he : ρ (x i*y i)=ρ (y i*x i) := by rw [map_mul,map_mul,hx,one_mul,mul_one]
  rw [map_mul,he,←map_mul,mul_inv_cancel,map_one]

local instance compactT : CompactSpace T :=
  inferInstanceAs (CompactSpace (Fin 2 → Fin 2 → ℤ_[2]))

variable (u : Ultrafilter I)

def ultra (f : I → T) := (u.map f).lim

theorem ultra_tendsto (f : I → T) : Tendsto f (u:Filter I) (𝓝 (ultra u f)) := by
  rw [Tendsto,←Ultrafilter.coe_map]
  exact Ultrafilter.le_nhds_lim _

def limit (u : Ultrafilter I) (ρ : G →* T) : (I → G) →* T where
  toFun g := ultra u (fun i => ρ (g i))
  map_one' := by
    simp only [Pi.one_apply,map_one]
    exact tendsto_nhds_unique (ultra_tendsto u _) tendsto_const_nhds
  map_mul' g h := by
    simp only [Pi.mul_apply,map_mul]
    exact tendsto_nhds_unique (ultra_tendsto u _)
      ((ultra_tendsto u (fun i => ρ (g i))).mul (ultra_tendsto u (fun i => ρ (h i))))

theorem limit_const (ρ : G →* T) (g : G) : limit u ρ (fun _ => g)=ρ g :=
  tendsto_nhds_unique (ultra_tendsto u (fun _ => ρ g)) tendsto_const_nhds

theorem limit_one (hx : ∀ i, ρ (x i)=1) : limit u ρ x=1 := by
  change ultra u (fun i => ρ (x i))=1
  simp only [hx]
  exact tendsto_nhds_unique (ultra_tendsto u _) tendsto_const_nhds

theorem limit_det {σ : G ≃* G} (hd : ∀ g, (ρ g).det=(ρ (σ g)).det) (x : I → G) :
    (limit u ρ x).det=(limit u ρ (flip I σ x)).det := by
  have he : Continuous (fun A : T => A.det) := continuous_id.matrix_det
  have hx := (he.tendsto _).comp (ultra_tendsto u (fun i => ρ (x i)))
  have hy := (he.tendsto _).comp (ultra_tendsto u (fun i => ρ (flip I σ x i)))
  exact tendsto_nhds_unique hx
    (hy.congr (fun i => (hd (x i)).symm))

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.limit_det
#print axioms DotsCurve.TateImage.comm_joint