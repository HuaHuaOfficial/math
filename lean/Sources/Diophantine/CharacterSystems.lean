import DotsSystemMap

/-! CP111. The sign twist and the two-coset permutation system,
with the restricted action at every local site. -/
noncomputable section
namespace DotsCurve.Center.System
open AstraSelmer Filter
open scoped Classical Topology

section Elementary
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

def twistOp (a : ℤˣ) (f : X →+ X) : X →+ X := if a = 1 then f else -f

def pairOp (a : ℤˣ) (f : X →+ X) : X × X →+ X × X :=
  if a = 1 then f.prodMap f else
    (f.comp (AddMonoidHom.snd X X)).prod (f.comp (AddMonoidHom.fst X X))

theorem twist_comp (a b : ℤˣ) {f g h : X →+ X} (he : ∀ x, h x = f (g x)) (x : X) :
    twistOp (a*b) h x = twistOp a f (twistOp b g x) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> simp [twistOp,he]

theorem pair_comp (a b : ℤˣ) {f g h : X →+ X} (he : ∀ x, h x = f (g x)) (x : X×X) :
    pairOp (a*b) h x = pairOp a f (pairOp b g x) := by
  rcases Int.units_eq_one_or a with rfl|rfl <;>
    rcases Int.units_eq_one_or b with rfl|rfl <;> simp [pairOp,Prod.map,he]

theorem twisted_map (a : ℤˣ) {f : X →+ X} {g : Y →+ Y} (r : X →+ Y)
    (he : ∀ x, r (f x) = g (r x)) (x : X) :
    r (twistOp a f x) = twistOp a g (r x) := by
  unfold twistOp
  split <;> simp [he]

theorem paired_map (a : ℤˣ) {f : X →+ X} {g : Y →+ Y} (r : X →+ Y)
    (he : ∀ x, r (f x) = g (r x)) (x : X × X) :
    r.prodMap r (pairOp a f x) = pairOp a g (r.prodMap r x) := by
  unfold pairOp
  split <;> simp [Prod.map,he]
end Elementary

variable (D : System) (χ : Quad ℚ)

theorem sign_stable : ∀ᶠ σ in 𝓝 (1 : Γ ℚ), χ σ = 1 :=
  χ.continuous.continuousAt.eventually
    (show ∀ᶠ x in 𝓝 (χ 1), x = 1 from (isOpen_discrete ({1} : Set ℤˣ)).mem_nhds (map_one χ))

def twist : System where
  A := D.A
  ρ σ := twistOp (χ σ) (D.ρ σ)
  one x := by simp [twistOp,D.one]
  mul σ τ x := by rw [map_mul];exact twist_comp _ _ (D.mul σ τ) x
  stable x := by
    filter_upwards [sign_stable χ,D.stable x] with σ h h'
    simp [twistOp,h,h']
  B := D.B
  ρv v σ := twistOp (χ (resGal (placeMap v) σ)) (D.ρv v σ)
  onev v x := by simp [twistOp,D.onev]
  mulv v σ τ x := by rw [map_mul,map_mul]; exact twist_comp _ _ (D.mulv v σ τ) x
  r := D.r
  equiv v σ x := twisted_map _ _ (D.equiv v σ) x

def paired : System where
  A := D.A × D.A
  ρ σ := pairOp (χ σ) (D.ρ σ)
  one x := by simp [pairOp,Prod.map,D.one]
  mul σ τ x := by rw [map_mul];exact pair_comp _ _ (D.mul σ τ) x
  stable x := by
    filter_upwards [sign_stable χ,D.stable x.1,D.stable x.2] with σ h h₁ h₂
    simp [pairOp,Prod.map,h,h₁,h₂]
  B v := D.B v × D.B v
  ρv v σ := pairOp (χ (resGal (placeMap v) σ)) (D.ρv v σ)
  onev v x := by simp [pairOp,Prod.map,D.onev]
  mulv v σ τ x := by rw [map_mul,map_mul]; exact pair_comp _ _ (D.mulv v σ τ) x
  r v := (D.r v).prodMap (D.r v)
  equiv v σ x := paired_map _ _ (D.equiv v σ) x

end DotsCurve.Center.System
#print axioms DotsCurve.Center.System.twist
#print axioms DotsCurve.Center.System.paired
