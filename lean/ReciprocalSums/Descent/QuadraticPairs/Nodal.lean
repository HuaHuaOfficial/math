import ReciprocalSums.Descent.QuadraticPairs.Fixed
import ReciprocalSums.WeilPairing.Units

/-! An intrinsic chart for odd-place Kummer descent.  The smooth part
is closed under taking *a choice* of halves even for a nonunit scale.
The bad direction is handled by translation, not by discarding points. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer Filter Finset IsUltrametricDist WeierstrassCurve
open ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
variable {m:ℚ_[p]}
variable {P Q:Geom m} {U:Subgroup (Γ ℚ_[p])} {e:ℕ}
variable {x y z a d l:(PadicAlgCl p)}

lemma four (ho:p≠2) : ‖(4:(PadicAlgCl p))‖=1:=by
  rw [show (4:(PadicAlgCl p))=2*2 by norm_num,norm_mul,two ho,one_mul]

def Regular (a d:(PadicAlgCl p)) (P:Geom m):Prop:= P=0 ∨ 1≤‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d P‖

lemma outer_half (h:doubles l x z) (ho:p≠2) (h₀:0<‖l‖) (hz:1≤‖z‖)
    (hx:‖x‖<1) : 0<‖x‖ ∧ ‖x‖≤‖l‖:=by
  have he:=h.norm_eq (four ho)
  constructor
  · by_contra! hh
    have h':x=0:=norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
    rw [h',zero_pow (by decide : (2:ℕ)≠0),zero_sub,norm_neg,norm_zero,mul_zero,
      zero_mul,zero_mul] at he
    exact (pow_pos h₀ 2).ne' he
  by_contra! hxl
  have hxx:‖x^2‖<‖x‖:=by
    rw [norm_pow,sq]
    exact mul_lt_of_lt_one_right (h₀.trans hxl) hx
  rw [sub_one hx,mul_one,gap hxl,mul_assoc,←sq] at he
  have hh:=(sub_max (x^2) l).trans_lt (max_lt hxx hxl)
  have h':‖x^2-l‖^2<‖x‖^2:=pow_lt_pow_left₀ hh (norm_nonneg _) (by decide)
  exact h'.not_ge ((le_mul_of_one_le_left (sq_nonneg _) hz).trans_eq he.symm)

structure Cluster (m:ℚ_[p]) (a d l:(PadicAlgCl p)) : Prop where
  coord:Chart (ι ℚ_[p] m) a d l
  rational:∀g:(Γ ℚ_[p]),g a=a ∧ g d=d ∧ g l=l
  small:‖l‖<1
  pos:0<‖l‖
  clean:∀P:Geom m,Regular a d P→Clear m P

theorem Cluster.smooth (h:Cluster m a d l) (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    Smooth m (Regular a d):=by
  refine ⟨h.clean,fun P hP=>?_⟩
  rcases hP with rfl|hp
  · exact ⟨0,add_zero _,Or.inl rfl⟩
  by_cases hz:P=0
  · exact ⟨0,(add_zero _).trans hz.symm,Or.inl rfl⟩
  obtain ⟨Q,hQ⟩:=geometric_half hm hl P
  by_cases hq:1≤‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d Q‖
  · exact ⟨Q,hQ,Or.inr hq⟩
  have hn:Q+Q≠0:=by rw [hQ];exact hz
  have hd:=h.coord.duplicate hn
  rw [hQ] at hd
  obtain ⟨h₁,h₂⟩:=outer_half hd ho h.pos hp (lt_of_not_ge hq)
  have ht:=h.coord.translate (emb_zero hm) (emb_one hl) (P:=Q)
    (by intro e';rw [e',add_zero] at hn;exact hn rfl) (norm_pos_iff.mp h₁)
  refine ⟨Q+root (emb_zero hm) (emb_one hl) h.coord.root,?_,Or.inr ?_⟩
  · rw [add_add_add_comm,hQ,root_twice,add_zero]
  apply le_of_mul_le_mul_right _ h₁
  rw [one_mul,←norm_mul,ht]
  exact h₂

lemma Exterior.unit (x:(PadicAlgCl p)) (h:‖d‖=1):Exterior x d:=by
  rw [Exterior,h]
  exact ⟨fun r=>lt_irrefl _ (r.1.trans r.2),fun r=>lt_irrefl _ (r.1.trans r.2)⟩

lemma Exterior.large (h:‖d‖≤‖x‖) (hx:1≤‖x‖) : Exterior x d:=
  ⟨fun r=>not_lt.mpr hx r.2,fun r=>not_lt.mpr h r.2⟩

theorem choose_cluster (hm:m≠0) (hl:m≠1) :
    Smooth m (fun _=>True) ∨ ∃a d l:(PadicAlgCl p),Cluster m a d l:=by
  let w:=ι ℚ_[p] m
  have h₀:w≠0:=emb_zero hm
  have h₁:w≠1:=emb_one hl
  rcases lt_trichotomy ‖w‖ 1 with hs|hs|hs
  · right
    refine ⟨0,1,w,⟨one_ne_zero,by ring,by unfold w;ring,by unfold w;ring⟩,
      fun g=>⟨map_zero g,map_one g,g.commutes m⟩,hs,norm_pos_iff.mpr h₀,?_⟩
    have hw:=sub_one hs
    intro P hP
    cases P with
    | zero=>trivial
    | some x y h=>
      have hx:1≤‖x‖:=by
        rcases hP with hP|hP
        · cases hP
        change 1≤‖(x-0)/1‖ at hP
        simpa using hP
      exact ⟨Exterior.large (hs.le.trans hx) hx,Exterior.unit _ hw⟩
  · have hw:‖w-1‖≤1:=(sub_max w 1).trans (max_le hs.le (norm_one (α:=(PadicAlgCl p))).le)
    rcases hw.eq_or_lt with hw|hw
    · left
      constructor
      · intro P _
        cases P with
        | zero=>trivial
        | some x y h=>exact ⟨Exterior.unit _ hs,Exterior.unit _ hw⟩
      intro P _
      obtain ⟨Q,hQ⟩:=geometric_half hm hl P
      exact ⟨Q,hQ,trivial⟩
    right
    refine ⟨1,-1,1-w,⟨neg_ne_zero.mpr one_ne_zero,by ring,by unfold w;ring,by unfold w;ring⟩,
      fun g=>⟨map_one g,by rw [map_neg,map_one],by unfold w;rw [map_sub,map_one,g.commutes]⟩,
      by rw [norm_sub_rev];exact hw,norm_pos_iff.mpr (sub_ne_zero.mpr h₁.symm),?_⟩
    intro P hP
    cases P with
    | zero=>trivial
    | some x y h=>
      have hx:1≤‖x-1‖:=by
        rcases hP with hP|hP
        · cases hP
        change 1≤‖(x-1)/(-1)‖ at hP
        simpa only [norm_div,norm_neg,norm_one,div_one] using hP
      exact ⟨Exterior.unit _ hs,Exterior.large (hw.le.trans hx) hx⟩
  right
  change 1<‖ι ℚ_[p] m‖ at hs
  have hu:=emb_zero hm
  refine ⟨0,ι ℚ_[p] m,(ι ℚ_[p] m)⁻¹,
    ⟨hu,by ring,by field_simp <;> ring,by field_simp <;> ring⟩,
    fun g=>⟨map_zero g,g.commutes m,by rw [map_inv₀,g.commutes]⟩,
    by rw [norm_inv];exact inv_lt_one_of_one_lt₀ hs,
    norm_pos_iff.mpr (inv_ne_zero hu),?_⟩
  intro P hP
  cases P with
  | zero=>trivial
  | some x y h=>
    have hx:‖ι ℚ_[p] m‖≤‖x‖:=by
      rcases hP with hP|hP
      · cases hP
      change 1≤‖(x-0)/(ι ℚ_[p] m)‖ at hP
      rw [sub_zero,norm_div,le_div_iff₀ (norm_pos_iff.mpr hu),one_mul] at hP
      exact hP
    change Exterior x (ι ℚ_[p] m) ∧ Exterior (x-1) (ι ℚ_[p] m-1)
    refine ⟨Exterior.large hx (hs.le.trans hx),?_⟩
    have hx':=gap ((norm_one (α:=(PadicAlgCl p))).trans_lt (hs.trans_le hx))
    have hm':=gap ((norm_one (α:=(PadicAlgCl p))).trans_lt hs)
    exact Exterior.large (by rw [hm',hx'];exact hx) (by rw [hx'];exact hs.le.trans hx)

end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end
