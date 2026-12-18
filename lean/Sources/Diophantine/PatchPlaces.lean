import DotsNegativeStage

/-! Real and p-adic quadratic characters and the actual finite patch
spaces. The subgroup away from S is defined by genuine local
triviality, not by an assumed list of generators. -/
noncomputable section
namespace DotsCurve
open AstraSelmer
open scoped Classical

abbrev Site := Option Nat.Primes

def atSite : Site → Type
  | none => ℝ
  | some p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    ℚ_[p.val]

instance siteField (v : Site) : Field (atSite v) := by
  cases v with
  | none => exact inferInstanceAs (Field ℝ)
  | some p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact inferInstanceAs (Field ℚ_[p.val])

instance siteCharZero (v : Site) : CharZero (atSite v) := by
  cases v with
  | none => exact inferInstanceAs (CharZero ℝ)
  | some p =>
    let _ : Fact p.val.Prime := ⟨p.property⟩
    exact inferInstanceAs (CharZero ℚ_[p.val])

abbrev placeMap (v : Site) : ℚ →+* atSite v := Rat.castHom _
abbrev QPair (F : Type) [Field F] := Additive (Quad F × Quad F)

theorem qpair_two {F : Type} [Field F] (x : QPair F) : (2:ℕ) • x=0 := by
  rw [two_smul]
  change x.toMul*x.toMul=1
  exact Prod.ext (show x.toMul.1*x.toMul.1=1 by
    simpa only [quad_inv] using inv_mul_cancel x.toMul.1)
    (show x.toMul.2*x.toMul.2=1 by simpa only [quad_inv] using inv_mul_cancel x.toMul.2)

scoped instance qpairModule (F : Type) [Field F] : Module (ZMod 2) (QPair F) :=
  AddCommGroup.zmodModule qpair_two

abbrev PatchSpace (S : Finset Site) := ∀ v : S, QPair (atSite v.val)

def restrictPair (v : Site) : QPair ℚ →+ QPair (atSite v) :=
  MonoidHom.toAdditive ((restrict (placeMap v)).prodMap (restrict (placeMap v)))

def onSites (S : Finset Site) : QPair ℚ →+ PatchSpace S :=
  AddMonoidHom.pi (fun v => restrictPair v.val)

variable {m : ℚ} (hm : m≠0) (hl : m≠1)

theorem place_ne_zero (v : Site) (hm : m≠0) : placeMap v m≠0 :=
  fun h => hm ((placeMap v).injective (h.trans (map_zero _).symm))

theorem place_ne_one (v : Site) (hl : m≠1) : placeMap v m≠1 :=
  fun h => hl ((placeMap v).injective (h.trans (map_one _).symm))

def localTwo (v : Site) : QPair (atSite v) →+ HOne (placeMap v m) :=
  kummerToH (place_ne_zero v hm) (place_ne_one v hl)

theorem localTwo_res (v : Site) (z : QPair ℚ) :
    localTwo hm hl v (restrictPair v z)=resH (placeMap v) m (kummerToH hm hl z) :=
  (resH_kummer (placeMap v) hm hl (place_ne_zero v hm) (place_ne_one v hl) z.toMul).symm

theorem all_sites_iff (P : ∀ F : Type, [Field F] → [CharZero F] → Prop) :
    (P ℝ ∧ ∀ p : ℕ, [Fact p.Prime] → P ℚ_[p]) ↔ ∀ v : Site, P (atSite v) := by
  constructor
  · rintro ⟨hr,hf⟩ (_|p)
    · exact hr
    exact @hf p.val ⟨p.property⟩
  intro h
  exact ⟨h none,fun p hp => h (some ⟨p,hp.out⟩)⟩

theorem all_places (x : HOne m) :
    x∈Sha m ↔ ∀ v : Site, resH (placeMap v) m x=0 :=
  all_sites_iff (fun F _ _ => resH (Rat.castHom F) m x=0)

def outsideSites (S : Finset Site) : AddSubgroup (QPair ℚ) :=
  ⨅ v : Site, ⨅ (_ : v∉S), (localTwo hm hl v).ker.comap (restrictPair v)

theorem outsideSites_iff (S : Finset Site) (z : QPair ℚ) :
    z∈outsideSites hm hl S ↔ ∀ v : Site, v∉S → localTwo hm hl v (restrictPair v z)=0 := by
  simp only [outsideSites,AddSubgroup.mem_iInf,AddSubgroup.mem_comap,AddMonoidHom.mem_ker]

def globalSpace (S : Finset Site) : Submodule (ZMod 2) (PatchSpace S) :=
  AddSubgroup.toZModSubmodule 2 ((outsideSites hm hl S).map (onSites S))

def localSpace (S : Finset Site) : Submodule (ZMod 2) (PatchSpace S) :=
  AddSubgroup.toZModSubmodule 2 (AddSubgroup.pi Set.univ (fun v => (localTwo hm hl v.val).ker))

theorem mem_globalSpace (S : Finset Site) (u : PatchSpace S) :
    u∈globalSpace hm hl S ↔ ∃ z∈outsideSites hm hl S, onSites S z=u :=
  AddSubgroup.mem_map

theorem mem_localSpace (S : Finset Site) (u : PatchSpace S) :
    u∈localSpace hm hl S ↔ ∀ v : S, localTwo hm hl v.val (u v)=0 := by
  change (∀ v∈(Set.univ : Set S), u v∈(localTwo hm hl v.val).ker) ↔ _
  simp only [Set.mem_univ,forall_const,AddMonoidHom.mem_ker]

end DotsCurve
#print axioms DotsCurve.qpair_two
#print axioms DotsCurve.localTwo_res
#print axioms DotsCurve.all_places
#print axioms DotsCurve.mem_globalSpace
#print axioms DotsCurve.mem_localSpace
