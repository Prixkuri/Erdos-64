"""Replay selected finite checks with assertions enabled. No downloads or generators."""
import argparse
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
SUITES = {
    'blocks': [
        'verify_pentagon_factor_returns.py',
        'verify_pentagon_clusters.py',
        'verify_triangle_hexagons.py',
        'verify_mixed_hexagon_gluing.py',
        'verify_three_hexagon_patch.py',
        'verify_rooted_triangle_cores.py',
        'verify_prism_twelve_anchor.py',
        'verify_three_ordinary_hexagons.py',
        'verify_small_theta_chains.py',
        'verify_theta_log_routes.py',
        'verify_five_port_kernels.py',
    ],
    'constructions': [
        'verify_erdos64_370.py',
        'verify_f6.py k3_g15_n620.g6 k3_g15_n620.choices',
        'crosscheck_9076.py',
        'verify_f6.py splice-f6-ranked.g6 splice-f6-ranked.choices',
        'crosscheck_splice_f6.py splice-f6-ranked.g6 splice-f6-ranked.choices',
        'check_g14_obstruction.py',
    ],
    'covers': [
        'verify-abelian-quotients.mjs ' + ' '.join(
            p.name for p in sorted(HERE.glob('abelian-*.json'))),
        'verify_nilpotent_cover_thetas.py ' + ' '.join(
            p.name for p in sorted(HERE.glob('nilpotent-*-thetas.json'))),
    ],
    'monodromy': [
        'verify_class_two_small_quotients.py',
        'verify_heisenberg_small_lattices.py',
        'verify_class_three_small_planar.py',
        'eg64_class_three_repeated_labels.py',
        'verify_class_three_small_repeated.py',
        'verify_haar_class_three.py',
    ],
    'planar': [
        'eg64_weighted_plane_verify.py',
        'eg64_six_hub_triangles.mjs',
        'eg64_six_degree_patch_faces.py',
        'eg64_planar_three_triangles_verify.py',
        'verify-diameter-triangle.mjs',
    ],
    'cactus': [
        'verify_dec10_two_mark_unicycle.py',
        'verify_dec10_two_mark_cactus.py',
        'verify_dec10_two_mark_all_cacti.py',
        'audit_dec10_recursive_cactus.py',
        'verify_dec10_two_mark_end_cycles.py',
        'verify_dec10_terminal_odd_cactus.py',
        'verify_dec10_short_theta.py',
        'verify_dec10_theta_shallow_branches.py',
        'verify_dec10_short_theta_compressed.py',
        'verify_dec10_theta_pole_windows.py',
    ],
    'chords': [
        'verify_dec10_span_density.py',
        'crosscheck_dec10_span_density.mjs',
        'check_dec10_all_span_cases.py',
        'check_dec10_span_equality.py',
        'verify_dec10_span_five.py',
        'crosscheck_dec10_five_exact.py',
        'verify_dec10_twelve_leaf_cycle.py',
        'verify_dec10_projection.py',
        'verify_dec10_projection.py 4',
        'crosscheck_dec10_projection.mjs 4',
        'verify_dec10_local_squares.py',
        'verify_hamiltonian_chord_windows.mjs',
        'verify_two_port_distance_layers.py',
        'verify_dec10_projection.py 3 3,4,8,16',
        'crosscheck_dec10_projection.mjs 3 3,4,8,16',
        'verify_dec10_projection.py 3 4,6,8,16',
        'crosscheck_dec10_projection.mjs 3 4,6,8,16',
        'verify_dec10_projection.py 3 4,7,8,16',
        'crosscheck_dec10_projection.mjs 3 4,7,8,16',
    ],
    'shores': [
        'verify_dec10_compact_shore.py 1 2 3 4 5 6',
        'crosscheck_dec10_compact_shore.mjs 1 2 3 4 5 6',
        'verify_dec10_radius2_shortcut.mjs -1 -2 -3 1 2 3',
        'crosscheck_dec10_radius2_shortcut.mjs -1 -2 -3 1 2 3',
        'verify_dec10_leaf_factors.py',
        'crosscheck_dec10_leaf_factors.py',
    ],
    'local': [
        'verify_leaf_block_spectrum.py',
        'verify_two_four_rung_blocks.mjs',
        'verify_cycle_tripod_shapes.mjs',
    ],
    'further': [
        'verify_cubic_path_expansions.py',
        'verify_dec10_max_orbits.py 6 7 8 9 10 11 12',
        'verify_dec10_fd_tree.py',
        'verify_defect_triangle_core.py',
        'verify_projective_seven_example.py',
        'verify_short_terminal_ears.py',
        'crosscheck_short_terminal_ears.mjs',
        'verify_period_sixteen_four_branches.py',
        'verify_opposite_four_boundary.py',
        'verify_cycle_permutation_n_plus_four.mjs 28',
        'verify_hamiltonian_two_span_universal.mjs',
        'verify_pathwidth_four.py 4 8 --fixed-pair',
        'verify_edge_closure.py',
        'verify_two_ended_three_orbits.py',
        'verify_heptagon_paths.py',
        'verify_nonagon_fan.py',
        'verify_sparse_pentagon_clusters.py',
    ],
}


def command(item):
    script, *args = item.split()
    prefix = [sys.executable, '-E', '-B', '-X', 'utf8'] if script.endswith('.py') else ['node']
    return [*prefix, script, *args]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('suite', choices=['all', *SUITES], nargs='?', default='all')
    parser.add_argument('--list', action='store_true', help='show commands without running them')
    args = parser.parse_args()
    if not __debug__:
        parser.error('use Python without -O')
    if len(list(HERE.glob('abelian-*.json'))) != 18 or len(list(HERE.glob('nilpotent-*-thetas.json'))) != 6:
        parser.error('the cover certificate collection is incomplete')
    count = 0
    for suite, items in SUITES.items():
        if args.suite not in ('all', suite):
            continue
        for item in items:
            print(f'[{suite}] {item}', flush=True)
            if not args.list:
                subprocess.run(command(item), cwd=HERE, check=True)
            count += 1
    if not args.list:
        print(f'{count} commands exited successfully. Inspect the output for the tested ranges.')


if __name__ == '__main__':
    main()
