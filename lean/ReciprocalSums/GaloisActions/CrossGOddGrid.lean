import ReciprocalSums.Descent.QuadraticPairs.OddCost

/-! An inertia bound for a possibly ramified square-root chart.  The subgroup
where division is performed need not itself contain a uniformizer flip:
only the projected x-coordinates enter the valuation grid, and it suffices
that they descend on the original two-power quotient. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 700000
namespace ReciprocalSums.EllipticCurves.Tower.Binary.Odd
open ReciprocalSums.EllipticCurves ReciprocalSums.Selmer Filter Finset IsUltrametricDist WeierstrassCurve
open ReciprocalSums.WeilPairing.FixedOdd.Node
open scoped Classical Topology
variable {p:ℕ} [hp:Fact p.Prime]
variable {m:ℚ_[p]}
variable {P Q:Geom m} {U:Subgroup (Γ ℚ_[p])} {e:ℕ}
variable {x y z a d l:(PadicAlgCl p)} {g:(Γ ℚ_[p])}
variable {B:Type} [Group B] [Finite B] {h:ℕ}

theorem Cluster.grid_multiple (hc:Cluster m a d l) (ho:p≠2) {b:ℕ} (hb:‖l‖=‖(p:(PadicAlgCl p))‖^b)
    (w:(Γ ℚ_[p])→*B) (hw:Nat.card B=2^h) (hs:∀σ:(Γ ℚ_[p]),w σ=1→∀k:ℕ, σ (rawX (k • P))=rawX (k • P))
    (hg:Gentle g) (hy:y^2=(p:(PadicAlgCl p))) (hf:g y= -y) (hgw:w g=1) :
    ∃j:ℕ,0<j ∧ j≤2*(b+1) ∧ Regular a d (j • P):=by
  by_contra! hbad
  let Q (i:Fin (b+1)):= (i.val+1) • P
  let x (i:Fin (b+1)):=ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i)
  have hd (i:Fin (b+1)):Q i+Q i≠0 ∧ ‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i+Q i)‖<1:=by
    have h':¬Regular a d (Q i+Q i):=by
      unfold Q
      rw [←add_smul]
      exact hbad _ (by omega) (by omega)
    exact ⟨fun e'=>h' (Or.inl e'),lt_of_not_ge fun e'=>h' (Or.inr e')⟩
  have hQ (i:Fin (b+1)):Q i≠0:=by
    intro he
    exact (hd i).1 (by rw [he,zero_add])
  have hx (i:Fin (b+1)):‖l‖<‖x i‖ ∧ ‖x i‖<1:=
    (hc.coord.duplicate (hd i).1).annulus (four ho) hc.pos hc.small (hd i).2
  have hnum (i:Fin (b+1)) : ∃k:Fin b,‖x i‖=‖(p:(PadicAlgCl p))‖^k.val:=by
    have hw':∀σ:(Γ ℚ_[p]),w σ=1→σ (x i)=x i:=by
      intro σ hσ
      change σ ((rawX ((i.val+1) • P)-a)/d)=(rawX ((i.val+1) • P)-a)/d
      rw [map_div₀,map_sub,hs σ hσ,(hc.rational σ).1,(hc.rational σ).2.1]
    obtain ⟨k,hk⟩:=grid w hw hw' ho hg hy hf hgw (hc.pos.trans (hx i).1) (hx i).2
    refine ⟨⟨k,?_⟩,hk⟩
    by_contra! h'
    exact (hx i).1.not_ge (hk.le.trans
      ((pow_le_pow_of_le_one (norm_nonneg _) p_small.le h').trans_eq hb.symm))
  choose f hf' using hnum
  obtain ⟨i,j,hij,hij'⟩:=Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have collide (i j:Fin (b+1)) (hne : j < i) (hij':f i=f j):False:=by
    have same:‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q j)‖=‖ReciprocalSums.WeilPairing.FixedOdd.Node.projected a d (Q i)‖:=by
      change ‖x j‖=‖x i‖
      rw [hf' j,hf' i,hij']
    rcases hc.collision ho (hQ i) (hQ j) (hx i).1 (hx i).2 same with ha|ha
    · unfold Q at ha
      rw [←add_smul] at ha
      exact hbad _ (by omega) (by omega) ha
    unfold Q at ha
    have hsub:(i.val+1) • P-(j.val+1) • P=(i.val-j.val) • P:=by
      apply sub_eq_iff_eq_add.mpr
      rw [←add_smul,show i.val-j.val+(j.val+1)=i.val+1 by omega]
    rw [hsub] at ha
    exact hbad _ (by omega) (by omega) ha
  rcases lt_or_gt_of_ne hij with h'|h'
  · exact collide j i h' hij'.symm
  exact collide i j h' hij'


theorem chart_cost (ho:p≠2) (hm:m≠0) (hl:m≠1) :
    ∃c:ℕ,∀{U:Subgroup (Γ ℚ_[p])},(∀σ∈U,Gentle σ)→
      (∃g∈U,∃y:(PadicAlgCl p),y^2=(p:(PadicAlgCl p)) ∧ g y= -y)→
      ∀{B:Type} [Group B] [Finite B] {h:ℕ} (w:(Γ ℚ_[p])→*B),Nat.card B=2^h→
      (∀σ∈U,w σ=1)→∀ (e:ℕ) (P:Geom m),
      (∀σ:(Γ ℚ_[p]),w σ=1→∀k:ℕ,σ (rawX (k • P))=rawX (k • P))→
      ∀ V:Subgroup (Γ ℚ_[p]),V≤U→FixedAt V P→Lift V e ((2:ℕ)^c • P) := by
  rcases choose_cluster hm hl with hsm|⟨a,d,l,hc⟩
  · refine ⟨2,?_⟩
    intro U hu hg B _ _ h w hw hs e P hd V hvU hP
    exact smooth_divide ho hm hl (fun σ hσ=>hu σ (hvU hσ)) hsm hP trivial e
  obtain ⟨v,hv⟩:=(InfiniteGalois.mem_range_algebraMap_iff_fixed (k:=ℚ_[p]) l).mpr
    (fun σ=>(hc.rational σ).2.2)
  have hv':‖v‖=‖l‖:=by rw [←PadicAlgCl.norm_extends p v,hv]
  have hv₀:0<v.valuation:=by
    have ht:=Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp (hc.pos.trans_eq hv'.symm))
    by_contra! h'
    exact hc.small.not_ge ((one_le_zpow₀ (by exact_mod_cast hp.out.one_lt.le : 1≤(p:ℝ))
      (neg_nonneg.mpr h')).trans_eq (ht.symm.trans hv'))
  let b:=v.valuation.toNat
  have hb:‖l‖=‖(p:(PadicAlgCl p))‖^b:=by
    rw [←hv',Padic.norm_eq_zpow_neg_valuation (norm_pos_iff.mp (hc.pos.trans_eq hv'.symm)),
      ←map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p,PadicAlgCl.norm_extends,Padic.norm_p,
      ←zpow_neg_one,←zpow_natCast]
    unfold b
    rw [Int.toNat_of_nonneg hv₀.le,←zpow_mul,neg_one_mul]
  refine ⟨8*(b+1),?_⟩
  intro U hu hg B _ _ h w hw hs e P hd V hvU hP
  obtain ⟨g,hg,y,hy,hf⟩:=hg
  obtain ⟨j,hj,hj',hr⟩:=hc.grid_multiple ho hb w hw hd (hu g hg) hy hf (hs _ hg)

  have hh:=smooth_divide ho hm hl (fun σ hσ=>hu σ (hvU hσ)) (hc.smooth ho hm hl) (hP.smul j) hr e
  rw [←mul_smul] at hh
  exact pay (by omega) (by omega) hP hh
end ReciprocalSums.EllipticCurves.Tower.Binary.Odd
end
