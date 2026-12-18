import DotsDistribution

/-! CP250a. Finite transfer with an actual character of the quotient
at the same finite precision. No averaging or division by two. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open G5.AstraTate G5.AstraShear AstraSelmer Center Evaluation Matrix Inert TateImage Finset Filter
open scoped Classical Topology

variable {χ : Quad ℚ} {J R S : Type*} [Group J] [Fintype J] [CommRing R] [CommRing S]
    (D : Distribution χ J) {m : ℚ} (U : Axes (Geom m)) (a : ℕ)
    (c : D.π.ker → Geom m)

def points (g : cutGroup χ) : J → V ℤ :=
  fun j => integral U a (D.terms c g j)

def raw (d : J → R) (g : cutGroup χ) : V R :=
  weight univ d (D.points U a c g)

def weighted (ψ : J →* R) (g : cutGroup χ) : V R :=
  ∑ j : J, ψ j • coeffs R U a (D.terms c g j)

variable {D U a c} {X Q : Geom m}

theorem raw_eval (d : J → S) (π : S →+* R) (ψ : J →* R) (hd : ∀ j, π (d j)=ψ j)
    (g : cutGroup χ) :
    (fun r => π (D.raw U a c d g r))=D.weighted U a c ψ g := by
  ext r
  simp only [raw,Inert.weight,points,weighted,Finset.sum_apply,map_sum,map_mul,hd,map_intCast,
    Pi.smul_apply,smul_eq_mul,coeffs]

theorem raw_lc (U : Axes (Geom m)) (d : J → R) (h : Descent X Q a D.π.ker c) :
    IsLocallyConstant (D.raw U a c d) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro g
  have h' : ∀ᶠ b in 𝓝 g, ∀ j, D.terms c b j=D.terms c g j :=
    eventually_all.mpr fun j => (IsLocallyConstant.iff_eventually_eq _).mp (terms_lc h j) g
  filter_upwards [h'] with b hb
  unfold raw points
  simp only [hb]

theorem weighted_cross (U : Axes (Geom m)) (π : ℤ_[2] →+* R)
    (ψ : J →* R) (hd : (2:R)^a=0) (h : Descent X Q a D.π.ker c)
    (g b : cutGroup χ) :
    D.weighted U a c ψ (g*b)=D.weighted U a c ψ g+
      ψ (D.π g) • ((overCut U χ g).map π *ᵥ D.weighted U a c ψ b) := by
  have hA : Describes U (move m g) (overCut U χ g) := matrix_spec U (rho m) g.val
  have hx (j : J) : (2^a:ℕ) • move m g (D.terms c b j)=0 := by
    rw [←map_nsmul,terms_tors h,map_zero]
  simp only [weighted,terms_cross h,coeffs_add U hd (terms_tors h g _) (hx _),
    smul_add,Finset.sum_add_distrib]
  congr 1
  ext r
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mulVec,dotProduct,Fin.sum_univ_two,
    Finset.mul_sum,←Finset.sum_add_distrib]
  refine Fintype.sum_equiv (Equiv.mulLeft (D.π g)⁻¹) _ _ (fun j => ?_)
  have hk : ψ (D.π g)*ψ ((D.π g)⁻¹*j)=ψ j := by rw [←map_mul,mul_inv_cancel_left]
  rw [show Equiv.mulLeft (D.π g)⁻¹ j=(D.π g)⁻¹*j from rfl,←hk]
  have hr := congrFun (coeffs_map π hd hA (terms_tors h b ((D.π g)⁻¹*j))) r
  erw [hr]
  simp only [mulVec,dotProduct,Fin.sum_univ_two]
  ring

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.weighted_cross
#print axioms DotsCurve.Derivative.Distribution.raw_lc

/-! CP250b. The quotient tests are automatic in compact
nonarchimedean rings. We use neighborhoods, not the adic topology
of an already localized field. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Filter
open scoped Classical Topology

variable {R I : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
    [CompactSpace R] [NonarchimedeanAddGroup R]

theorem ideal_inside {N : Set R} (h : N ∈ 𝓝 (0:R)) :
    ∃ V : Ideal R, (V:Set R) ∈ 𝓝 (0:R) ∧ (V:Set R) ⊆ N := by
  obtain ⟨W,hW⟩ := NonarchimedeanAddGroup.is_nonarchimedean N h
  let V : Ideal R :=
    { carrier := {x | ∀ r : R, r*x∈W}
      zero_mem' := fun r => by rw [mul_zero]; exact W.zero_mem
      add_mem' := fun {x y} hx hy r => by rw [mul_add];exact W.add_mem (hx r) (hy r)
      smul_mem' := fun c x hx r => by rw [smul_eq_mul,←mul_assoc];exact hx _ }
  refine ⟨V,?_,fun x hx => hW (by change x∈W;simpa only [one_mul] using (show ∀ r:R, r*x∈W from hx) 1)⟩
  obtain ⟨U,Z,_,hz,hU,hZ,huz⟩ := generalized_tube_lemma
    (isCompact_univ (X:=R)) (isCompact_singleton (x:=(0:R)))
      (W.isOpen.preimage (continuous_mul (M:=R))) (by
        rintro ⟨r,x⟩ ⟨_,hx⟩
        change x=0 at hx
        change r*x∈W
        rw [hx,mul_zero]
        exact W.zero_mem)
  refine mem_of_superset (hz.mem_nhds (hZ (Set.mem_singleton _))) ?_
  exact fun x hx r => huz (a:=(r,x)) ⟨hU (Set.mem_univ _),hx⟩

theorem zero_of_quotients [T2Space R] {u : Filter I} [u.NeBot]
    {z : I → R} {x : R} (h : Tendsto z u (𝓝 x))
    (he : ∀ V : Ideal R, (V:Set R)∈𝓝 (0:R) →
      ∀ᶠ i in u, Ideal.Quotient.mk V (z i)=0) : x=0 := by
  apply tendsto_nhds_unique h
  intro N hN
  obtain ⟨V,hV,hVN⟩ := ideal_inside hN
  change ∀ᶠ i in u, z i∈N
  filter_upwards [he V hV] with i hi
  exact hVN (Ideal.Quotient.eq_zero_iff_mem.mp hi)

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.zero_of_quotients

/-! CP250c. Limiting unnormalized finite-quotient weights. It suffices
that they are characters at every fixed precision, eventually. No
single integral lift to a character of every finite group is required. -/
noncomputable section
namespace DotsCurve.Derivative.Distribution
open Evaluation Filter Center AstraSelmer
open scoped Classical Topology PowerSeries.WithPiTopology

attribute [local instance] compact_sheet na_sheet

variable {I : Type*} {J : I → Type*} [∀ i, Group (J i)]
    {u : Ultrafilter I} {d : ∀ i, J i → IntegralSheet}

def Compatible (u : Ultrafilter I) (d : ∀ i, J i → IntegralSheet) : Prop :=
  ∀ V : Ideal IntegralSheet, (V:Set IntegralSheet)∈𝓝 (0:IntegralSheet) →
    ∀ᶠ i in (u:Filter I), ∃ ψ : J i →* (IntegralSheet ⧸ V),
      ∀ j, Ideal.Quotient.mk V (d i j)=ψ j

def scalar (u : Ultrafilter I) (d : ∀ i, J i → IntegralSheet) (z : ∀ i, J i) :=
  atU u fun i => d i (z i)

theorem Compatible.one (h : Compatible u d) : scalar u d 1=1 := by
  apply sub_eq_zero.mp
  refine zero_of_quotients ((toU u (fun i => d i 1)).sub (tendsto_const_nhds (x:=(1:IntegralSheet)))) ?_
  intro V hV
  filter_upwards [h V hV] with i hi
  obtain ⟨ψ,hψ⟩ := hi
  simp only [map_sub,hψ,map_one,sub_self]

theorem Compatible.mul (h : Compatible u d) (x y : ∀ i, J i) :
    scalar u d (x*y)=scalar u d x * scalar u d y := by
  apply sub_eq_zero.mp
  refine zero_of_quotients ((toU u (fun i => d i (x i*y i))).sub
    ((toU u (fun i => d i (x i))).mul (toU u (fun i => d i (y i))))) ?_
  intro V hV
  filter_upwards [h V hV] with i hi
  obtain ⟨ψ,hψ⟩ := hi
  simp only [map_sub,hψ,map_mul,sub_self]

def Compatible.family (h : Compatible u d) : (∀ i, J i) →* IntegralSheet :=
  ⟨⟨scalar u d,h.one⟩,h.mul⟩

variable {χ : Quad ℚ} (D : ∀ i, Distribution χ (J i))

def diagonal : cutGroup χ →* (∀ i, J i) where
  toFun g := fun i => (D i).π g
  map_one' := funext fun i => map_one (D i).π 
  map_mul' g g' := funext fun i => map_mul (D i).π g g'

def extract : (I → ∀ i, J i) →* (∀ i, J i) where
  toFun x := fun i => x i i
  map_one' := rfl
  map_mul' _ _ := rfl

theorem diagonal_continuous [∀ i, TopologicalSpace (J i)] :
    Continuous (diagonal D) := by
  apply continuous_pi
  intro i
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_const_nhds.congr'
  have hh : Tendsto (fun b => g⁻¹*b) (𝓝 g) (𝓝 (1:cutGroup χ)) := by
    simpa only [inv_mul_cancel] using (show Continuous (fun b => g⁻¹*b) by fun_prop).tendsto g
  filter_upwards [hh.eventually ((D i).openKer.eventually_mem (D i).π.ker.one_mem)] with b hb
  change (D i).π (g⁻¹*b)=1 at hb
  rw [map_mul,map_inv,inv_mul_eq_one] at hb
  exact hb

end DotsCurve.Derivative.Distribution
#print axioms DotsCurve.Derivative.Distribution.Compatible.family
#print axioms DotsCurve.Derivative.Distribution.diagonal_continuous
