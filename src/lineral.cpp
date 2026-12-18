#include "internal.hpp"

namespace CaDiCaL {

/*------------------------------------------------------------------------*/

LinClause *Internal::new_lineral_clause (bool red, int glue, int64_t new_id) {
  assert (lin_clause.size () <= (size_t) INT_MAX);
  const int size = (int) lin_clause.size ();
  assert (size >= 2);

  if (glue >= size)
    glue = size - 1;

  size_t lin_bytes = 0;
  vector<int> *lin_data = lin_clause.data();
  for(int i = 0; i < size; i++) {
    lin_bytes += Lineral::bytes(lin_data[i].size());
  }
  size_t bytes = LinClause::bytes (size, lin_bytes);
  LinClause *lc = (LinClause *) new char[bytes];
  DeferDeleteArray<char> clause_delete ((char *) lc);

  lc->id = new_id ? new_id : ++clause_id;

  lc->conditioned = false;
  lc->covered = false;
  lc->enqueued = false;
  lc->frozen = false;
  lc->garbage = false;
  lc->gate = false;
  lc->hyper = false;
  lc->instantiated = false;
  lc->moved = false;
  lc->reason = false;
  lc->redundant = red;
  lc->transred = false;
  lc->subsume = false;
  lc->swept = false;
  lc->flushed = false;
  lc->vivified = false;
  lc->vivify = false;
  lc->used = 0;

  lc->glue = glue;
  lc->size = size;
  lc->pos = 2;

  for (int i = 0; i < size; i++) {
    lc->linerals[i].parity = lin_parity[i];
    lc->linerals[i].size = lin_data[i].size();
    for (int j = 0; j < size; j++) 
      (lc->linerals[i]).literals[j] = lin_data[i][j];
  }
  // Just checking that we did not mess up our sophisticated memory layout.
  // This might be compiler dependent though. Crucial for correctness.
  //
  assert (lc->bytes () == bytes);

  stats.clauses_now_total++;
  stats.clauses++;

  if (red) {
    stats.clauses_now_red++;
    stats.clauses_redundant++;
  } else {
    stats.irredundant_literals += size;
    stats.clauses_now_irr++;
    stats.clauses_irredundant++;
  }
  if (size == 2)
    new_binary_since_dedup = true;

  lclauses.push_back (lc);
  clause_delete.release ();
/*#ifdef LOGGING
  if (opts.logpointer)
    LOG (lc, "new pointer %p", (void *) lc);
  else
    LOG (lc, "new");
#endif

  if (likely_to_be_kept_clause (lc))
    mark_added (lc);*/

  return lc;
}


// New lineral clause added through the API, e.g., while parsing a DIMACS file.
// Also used by external_propagate in various different modes.
// clause, original, lrat_chain and external->eclause are set.
// from_propagator and force_no_backtrack change the behaviour.
// sometimes the pointer to the new clause is needed, therefore it is
// made sure that newest_clause points to the new clause upon return.

void Internal::add_new_original_lclause (int64_t id) {
  // TODO Adapt
  /*if (!from_propagator && level && !opts.ilb) {
    backtrack_without_updating_phases ();
  } else if (earliest_changed_val) {
    assert (val (earliest_changed_val));
    int new_level = var (earliest_changed_val).level - 1;
    assert (new_level >= 0);
    backtrack_without_updating_phases (new_level);
  }
  assert (!earliest_changed_val);*/
  LOG (original, "original clause");
  assert (clause.empty ());
  bool skip = false;
  unordered_set<int> learned_levels;
  size_t unassigned = 0;
  newest_clause = 0;
  if (always_sat) {
    LOG ("skipping clause since it is tautology");
    skip = true;
  } else if (unsat) {
    LOG ("skipping clause since formula is already inconsistent");
    skip = true;
  } else {
    assert (clause.empty ());
    for (const auto &lit : original) {
      int tmp = marked (lit);
      if (tmp > 0) {
        LOG ("removing duplicated literal %d", lit);
      } else if (tmp < 0) {
        LOG ("tautological since both %d and %d occur", -lit, lit);
        skip = true;
      } else {
        mark (lit);
        tmp = fixed (lit);
        if (tmp < 0) {
          LOG ("removing falsified literal %d", lit);
          if (lrat) {
            int elit = externalize (lit);
            unsigned eidx = (elit > 0) + 2u * (unsigned) abs (elit);
            // the external units are handled somewhere else
            if (!external->ext_units[eidx]) {
              int64_t uid = unit_id (-lit);
              lrat_chain.push_back (uid);
            }
          }
        } else if (tmp > 0) {
          LOG ("satisfied since literal %d true", lit);
          skip = true;
        } else {
          clause.push_back (lit);
          assert (flags (lit).status != Flags::UNUSED);
          tmp = val (lit);
          if (tmp)
            learned_levels.insert (var (lit).level);
          else
            unassigned++;
        }
      }
    }
    for (const auto &lit : original)
      unmark (lit);
  }
  if (skip) {
    if (from_propagator) {
      stats.up_learn_satisfied++;

      // In case it was a skipped external forgettable, we need to mark it
      // immediately as removed

      if (opts.check && is_external_forgettable (id))
        mark_garbage_external_forgettable (id);
    }
    if (proof) {
      proof->delete_external_original_clause (id, false, external->eclause);
    }
  } else {
    int64_t new_id = id;
    const size_t size = clause.size ();
    if (original.size () > size) {
      new_id = ++clause_id;
      if (proof) {
        if (lrat)
          lrat_chain.push_back (id);
        proof->add_derived_clause (new_id, false, clause, lrat_chain);
        proof->delete_external_original_clause (id, false,
                                                external->eclause);
      }
      external->check_learned_clause ();

      if (from_propagator) {
        // The original form of the added clause is immediately forgotten
        // TODO: shall we save and check the simplified form? (one with
        // new_id)
        if (opts.check && is_external_forgettable (id))
          mark_garbage_external_forgettable (id);
      }
    }
    external->eclause.clear ();
    lrat_chain.clear ();
    if (!size) {
      if (from_propagator)
        stats.up_learn_empty++;
      assert (!unsat);
      if (!original.size ())
        VERBOSE (1, "found empty original clause");
      else
        VERBOSE (1, "found falsified original clause");
      unsat = true;
      conflict_id = new_id;
      marked_failed = true;
      conclusion.push_back (new_id);
    } else if (size == 1) {
      handle_external_clause (0, new_id);
    } else {
      move_literals_to_watch ();
#ifndef NDEBUG
      check_watched_literal_invariants ();
#endif
      int glue = (int) (learned_levels.size () + unassigned);
      assert (glue <= (int) clause.size ());
      bool clause_redundancy = from_propagator && ext_clause_forgettable;
      Clause *c = new_clause (clause_redundancy, glue, new_id);
      original.clear ();
      handle_external_clause (c); // handle_external_clause uses clause
      watch_clause (c);           // and may change the watched literal
      clause.clear ();            // therefore it is cleared afterwards
      newest_clause = c;
    }
  }
  clause.clear ();
  lrat_chain.clear ();
}
}