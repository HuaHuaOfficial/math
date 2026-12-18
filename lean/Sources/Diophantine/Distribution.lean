import DotsCoupled

/-! CP249a. The actual finite-index transfer, before weighting.
Its restriction to the lower field is term by term conjugation,
with no coboundary term and no normalization by the index. -/
noncomputable section
namespace DotsCurve.Derivative
open AstraSelmer Center Filter
open scoped Classical Topology

structure Distribution (χ : Quad ℚ) (J : Type*) [Group J] where
  π : cutGroup χ →* J
  lift : J → cutGroup χ
  section_eq : ∀ i, π (lift i)=i
  openKer : IsOpen (π.ker : Set (cutGroup χ))

namespace Distribution
variable {χ : Quad ℚ} {J : Type*} [Group J] (D : Distribution χ J) {m : ℚ}
    {X Q : Geom m} {a : ℕ}

def coc (g : cutGroup χ) (j : J) : D.π.ker :=
  ⟨(D.lift j)⁻¹*g*D.lift ((D.π g)⁻¹*j),by
    rw [MonoidHom.mem_ker,map_mul,map_mul,map_inv,D.section_eq,D.section_eq]
    group⟩

theorem coc_mul (g h : cutGroup χ) (j : J) :
    D.coc (g*h) j=D.coc g j * D.coc h ((D.π g)⁻¹*j) := by
  apply Subtype.ext
  simp only [coc,Subgroup.coe_mul,map_mul,mul_inv_rev]
  rw [mul_assoc (D.π h)⁻¹]
  group

def terms (c : D.π.ker → Geom m) (g : cutGroup χ) (j : J) :=
  move m (D.lift j) (c (D.coc g j))

theorem terms_kernel (c : D.π.ker → Geom m) (g : D.π.ker) (j : J) :
    D.terms c g.val j=translate (D.lift j) c g := by
  have hp : D.π g.val=1 := g.property
  have he : D.coc g.val j=turned (D.lift j) g := by
    apply Subtype.ext
    simp only [coc,turned,hp,inv_one,one_mul]
  rw [terms,he];rfl

variable {D} {c : D.π.ker → Geom m}

theorem terms_tors (h : Descent X Q a D.π.ker c) (g : cutGroup χ) (j : J) :
    (2^a:ℕ) • D.terms c g j=0 := by
  rw [terms,←map_nsmul,h.torsion,map_zero]

theorem terms_cross (h : Descent X Q a D.π.ker c) (g b : cutGroup χ) (j : J) :
    D.terms c (g*b) j=D.terms c g j+move m g (D.terms c b ((D.π g)⁻¹*j)) := by
  rw [terms,coc_mul,h.crossed,map_add,add_comm,←move_mul,terms,terms,←move_mul]
  simp only [coc]
  rw [←mul_assoc,←mul_assoc,mul_inv_cancel,one_mul]

theorem terms_lc (h : Descent X Q a D.π.ker c) (j : J) :
    IsLocallyConstant (fun g => D.terms c g j) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have hc : ∀ᶠ b in 𝓝 g, D.π b=D.π g := by
    have hh : Tendsto (fun b => g⁻¹*b) (𝓝 g) (𝓝 (1:cutGroup χ)) := by
      simpa only [inv_mul_cancel] using (show Continuous (fun b => g⁻¹*b) by fun_prop).tendsto g
    filter_upwards [hh.eventually (D.openKer.eventually_mem D.π.ker.one_mem)] with b hb
    change D.π (g⁻¹*b)=1 at hb
    rwa [map_mul,map_inv,inv_mul_eq_one,eq_comm] at hb
  have ht : Tendsto (fun b => D.coc b j) (𝓝 g) (𝓝 (D.coc g j)) := by
    rw [tendsto_subtype_rng]
    let a : cutGroup χ := (D.lift j)⁻¹
    let z : cutGroup χ := D.lift ((D.π g)⁻¹*j)
    have hh : Tendsto (fun b : cutGroup χ => a*b*z) (𝓝 g) (𝓝 (a*g*z)) :=
      (tendsto_const_nhds.mul tendsto_id).mul tendsto_const_nhds
    apply hh.congr'
    filter_upwards [hc] with b hb
    simp only [coc,hb,a,z]
  filter_upwards [ht.eventually ((IsLocallyConstant.iff_eventually_eq _).mp h.continuous _)]
    with b hb
  exact congrArg (move m (D.lift j)) hb

end Distribution
end DotsCurve.Derivative
#print axioms DotsCurve.Derivative.Distribution.terms_cross
#print axioms DotsCurve.Derivative.Distribution.terms_lc

/-! CP249b. Honest finite-level Tate coordinates of geometric
points, read over any coefficient ring killing the given power of
two. No equality of arbitrarily chosen lifts is assumed. -/
noncomputable section
namespace DotsCurve.Inert
open G5.AstraTate Evaluation Matrix
open scoped Classical

variable {G R : Type*} [AddCommGroup G] [CommRing R]
    {U : Axes G} {a : ℕ} {X Y : G}

theorem coordinate_lift (U : Axes G) (h : (2^a:ℕ) • X=0) :
    ∃ v : V ℤ, ipoint U a v=X := by
  rw [←Nat.cast_smul_eq_nsmul ℤ,Nat.cast_pow,Nat.cast_ofNat] at h
  obtain ⟨i,j,he⟩ := coordinates U a h
  exact ⟨![i,j],he⟩

def integral (U : Axes G) (a : ℕ) (X : G) : V ℤ :=
  if h : (2^a:ℕ) • X=0 then (coordinate_lift U h).choose else 0

theorem integral_spec (U : Axes G) (h : (2^a:ℕ) • X=0) :
    ipoint U a (integral U a X)=X := by
  rw [integral,dite_eq_left h]
  exact (coordinate_lift U h).choose_spec

def coeffs (R : Type*) [CommRing R] (U : Axes G) (a : ℕ) (X : G) : V R :=
  fun j => (integral U a X j:R)

theorem coeffs_rep (hd : (2:R)^a=0) {v : V ℤ} (he : ipoint U a v=X) :
    coeffs R U a X=fun i => (v i:R) := by
  have hx : (2^a:ℕ) • X=0 := he ▸ ipoint_tors U a v
  have ht := (coordinates_iff U a).mp ((integral_spec U hx).trans he.symm)
  ext i
  have h : (2:ℤ)^a ∣ integral U a X i - v i := by
    fin_cases i
    · exact ht.1
    · exact ht.2
  have h' := map_dvd (Int.castRingHom R) h
  simpa only [map_pow,map_ofNat,hd,zero_dvd_iff,map_sub,sub_eq_zero,Int.coe_castRingHom,
    coeffs] using h'

theorem coeffs_add (U : Axes G) (hd : (2:R)^a=0)
    (hx : (2^a:ℕ) • X=0) (hy : (2^a:ℕ) • Y=0) :
    coeffs R U a (X+Y)=coeffs R U a X + coeffs R U a Y := by
  have he : ipoint U a (integral U a X + integral U a Y)=X+Y :=
    (combine_add ..).trans (congrArg₂ (·+·) (integral_spec U hx) (integral_spec U hy))
  rw [coeffs_rep hd he]
  ext i
  exact Int.cast_add .. 

theorem digits_eq (π : ℤ_[2] →+* R) (hd : (2:R)^a=0)
    {z : ℤ_[2]} {i : ℤ} (h : G5.AstraTate.digits a z=i) : π z=i := by
  have he : z-i∈RingHom.ker (PadicInt.toZModPow (p:=2) a) := by
    rw [RingHom.mem_ker,map_sub,map_intCast,sub_eq_zero]
    exact h
  rw [PadicInt.ker_toZModPow,Nat.cast_ofNat,Ideal.mem_span_singleton] at he
  have hp := map_dvd π he
  rwa [map_pow,map_ofNat,hd,zero_dvd_iff,map_sub,map_intCast,sub_eq_zero] at hp

theorem coeffs_map (π : ℤ_[2] →+* R) (hd : (2:R)^a=0)
    {A : Mat} {f : G →+ G} (ha : Describes U f A)
    (hx : (2^a:ℕ) • X=0) :
    coeffs R U a (f X) = A.map π *ᵥ coeffs R U a X := by
  obtain ⟨v,rfl⟩ := coordinate_lift U hx
  let y (i : ℕ) := ipoint U i v
  have hr : Rep U y (v 0) (v 1) :=
    fun i => ⟨_,_,map_intCast _ _,map_intCast _ _,rfl⟩
  obtain ⟨b,c,hb,hc,he⟩ := rep_map U ha hr a
  have he' : ipoint U a ![b,c] = f (ipoint U a v) := he
  rw [coeffs_rep hd he',coeffs_rep hd (v:=v) rfl]
  have h₀ := digits_eq π hd hb
  have h₁ := digits_eq π hd hc
  rw [map_add,map_mul,map_mul,map_intCast,map_intCast] at h₀ h₁
  ext i
  fin_cases i
  · simpa [mulVec,dotProduct,Fin.sum_univ_two] using h₀.symm
  · simpa [mulVec,dotProduct,Fin.sum_univ_two] using h₁.symm

end DotsCurve.Inert
#print axioms DotsCurve.Inert.coeffs_map
#print axioms DotsCurve.Inert.coeffs_add
